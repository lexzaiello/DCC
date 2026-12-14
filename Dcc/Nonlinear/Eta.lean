import Dcc.Ast
import Dcc.Ast.View
import Dcc.Ast.Points
import Dcc.Relation
import Mathlib.Tactic.IntervalCases

/-
η-expansion:

(Id A) →η ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗)
(`B x) →η ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗)

To avoid infinite loops, η-expansion is not considered on Λ
terms. η-expansion is only considered on terms whose point-arity
is less than 3 (such as Π). congrFun and congrArg hold in general,
but there are specific rules for ((Π B C) x).

Also, we have the η-rule for Π types:
((Π B C) x) →η ((Π (`𝟙 (B x)) (`𝟙 (C x))) ∗)

((Π (`𝟙 (B x)) (C x)) ∗) is considered to be the canonical form for Π types, however,
so we guard against this form. We also additionally do not follow the η-expansions
for (`𝟙 (B x)) in Π, so instead we recurse on B.

Also, double arrows such as this ((Π (`𝟙 A) (`𝟙 (`A ((Π B₂ C₂) x₂)))) ∗) are reduced to
((Π (`𝟙 A) (`𝟙 (Π (`A (B₂ x₂)) (`A (C₂ x₂))))) ∗)

We also do η-expansion for Σ. Canonical forms for Σ are: (,B ((Fst B₂) x) ((Snd B₃) x))
(,B x y) is not η-canonical
----------------------------
(,B x y) →η (,B ((Fst B) (,B x y)) ((Snd B) (,B x y)))
-/

namespace Expr

open Dsl in
inductive IsPiCanon : Expr → Type
  | mk : IsPiCanon (DCC ((Π (`𝟙 A) (`𝟙 B)) ∗))

open Dsl in
inductive IsDoubleArrow : Expr → Type
  | mk : IsDoubleArrow (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗))

open Dsl in
inductive IsMkcCanon : Expr → Type
  | mk : IsMkcCanon (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))

def is_pi_canon (e : Expr) : Option (IsPiCanon e) :=
  open Dsl in match e with
  | (DCC ((Π (`𝟙 A) (`𝟙 B)) ∗)) => .some (by constructor)
  | _ => .none

def is_double_arrow (e : Expr) : Option (IsDoubleArrow e) :=
  open Dsl in match e with
  | (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗)) => .some (by constructor)
  | _ => .none

def is_mkc_canon (e : Expr) : Option (IsMkcCanon e) :=
  open Dsl in match e with
  | (DCC (,B ((Fst B₂) (,B₃ x y)) ((Snd B₄) (,B₅ x₂ y₂)))) =>
    if heq : (DCC (,B ((Fst B₂) (,B₃ x y)) ((Snd B₄) (,B₅ x₂ y₂)))) = (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y)))) then
      heq ▸ .some (by constructor)
    else .none
  | _ => .none

instance : View IsPiCanon where
  view := is_pi_canon

instance : View IsDoubleArrow where
  view := is_double_arrow

instance : View IsMkcCanon where
  view := is_mkc_canon

open Dsl in
inductive IsEtaRedex : Expr → Type
  | quot         : IsEtaRedex (DCC (`B x))
  | id           : IsEtaRedex (DCC (Id A))
  | double_arrow : IsEtaRedex (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗))
  | pi_eta       : (hn : IsPiCanon (DCC ((Π B C) x)) → False)
    → IsEtaRedex (DCC ((Π B C) x))
  | mkc_eta      : (hn : IsMkcCanon (DCC (,B x y)) → False)
    → IsEtaRedex (DCC (,B x y))

def is_eta_redex (e : Expr) : Option (IsEtaRedex e) :=
  open Dsl in match e with
  | (DCC (`B x))
  | (DCC (Id A)) => .some (by constructor)
  | (DCC ((Π B C) x)) =>
    match View.view' (r := IsPiCanon) (DCC ((Π B C) x)) with
    | .inl (.mk (A := A) (B := B)) =>
      match View.view (r := IsDoubleArrow) (DCC ((Π (`𝟙 A) (`𝟙 B)) ∗)) with
      | .some .mk => .some .double_arrow
      | .none => .none
    | .inr ⟨hn⟩ => .some (.pi_eta hn)
  | (DCC (,B x y)) =>
    match View.view' (r := IsMkcCanon) _ with
    | .inr ⟨hn⟩ => .some (.mkc_eta hn)
    | .inl _ => .none
  | _ => .none

open Dsl in
def IsEtaRedex.complete (h : IsEtaRedex e) : is_eta_redex e = .some h := by
  cases h
  case quot | id => simp [is_eta_redex]
  case double_arrow A A₂ B₂ C₂ x₂ =>
    let h₁ : IsDoubleArrow (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗)) := .mk
    let h₂ : IsPiCanon (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗)) := .mk
    simp [is_eta_redex, View.complete' _ h₂, View.view, is_double_arrow]
    grind
  case pi_eta B C x hn =>
    have heq := View.complete'' (r := IsPiCanon) ⟨hn⟩
    simp [is_eta_redex, heq]
  case mkc_eta B x y hn =>
    have heq := View.complete'' (r := IsMkcCanon) ⟨hn⟩
    simp [is_eta_redex, heq]

instance : View IsEtaRedex := ⟨is_eta_redex, IsEtaRedex.complete⟩

open Dsl in
inductive RedEta    : Expr → Expr → Prop
  | quot             : RedEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗))
  | id               : RedEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗))
  | double_arrow     : RedEta (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗))
                              (DCC ((Π (`𝟙 A) (`𝟙 (Π (`A (B₂ x₂)) (`A (C₂ x₂))))) ∗))
  | pi_cong₀         : RedEta τ τ' → RedEta (DCC (Π (`τ A) (`τ B))) (DCC (Π (`τ' A) (`τ' B)))
  | pi_cong₁         : RedEta A A' → RedEta (DCC (Π (`τ A) (`τ B))) (DCC (Π (`τ A') (`τ B)))
  | pi_cong₂         : RedEta B B' → RedEta (DCC (Π (`τ A) (`τ B))) (DCC (Π (`τ A) (`τ B')))
  | pi_eta           : (hn : IsPiCanon (DCC ((Π B C) x)) → False)
    → RedEta (DCC ((Π B C) x)) (DCC ((Π (`𝟙 (B x)) (`𝟙 (C x))) ∗))
  | mkc_eta          : (hn : IsMkcCanon (DCC (,B x y)) → False)
    → RedEta (DCC (,B x y)) (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))
  | mkc_cong₁        : RedEta B B'
    → RedEta (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))
             (DCC (,B' ((Fst B') (,B' x y)) ((Snd B') (,B' x y))))
  | mkc_cong₂        : RedEta x x'
    → RedEta (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))
             (DCC (,B ((Fst B) (,B x' y)) ((Snd B) (,B x' y))))
  | mkc_cong₃        : RedEta y y'
    → RedEta (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))
             (DCC (,B ((Fst B) (,B x y')) ((Snd B) (,B x y'))))
  | curr_quot_cong₁  : RedEta B B' → RedEta (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))) (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x)))
  | curr_quot_cong₂  : RedEta x x' → RedEta (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))) (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x')))
  | curr_id_cong     : RedEta A A' → RedEta (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A)))) (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))))
  | congr_fun        : RedEta f f' → RedEta (DCC (f x)) (DCC (f' x))
  | congr_arg        : RedEta x x' → RedEta (DCC (f x)) (DCC (f x'))
  | point            : (n : ℕ)
    → (hlt : point_arity e < 3)
    → (h   : n < point_arity e)
    → RedEta ((points e).get ⟨n, h⟩) p'
    → RedEta e (e.set_points ((points e).set n p'))

open Dsl in
inductive ParRedEta : Expr → Expr → Prop
  | quot            : ParRedEta B B' → ParRedEta x x' → ParRedEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | id              : ParRedEta A A' → ParRedEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))) ∗))
  | double_arrow    : ParRedEta A A'
    → ParRedEta A₂ A₂'
    → ParRedEta B₂ B₂'
    → ParRedEta C₂ C₂'
    → ParRedEta x₂ x₂'
    → ParRedEta (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗))
             (DCC ((Π (`𝟙 A') (`𝟙 (Π (`A' (B₂' x₂')) (`A' (C₂' x₂'))))) ∗))
  | pi_cong         : ParRedEta τ τ' → ParRedEta A A' → ParRedEta B B' → ParRedEta (DCC (Π (`τ A) (`τ B))) (DCC (Π (`τ' A') (`τ' B')))
  | mkc_cong        : ParRedEta B B'
    → ParRedEta x x'
    → ParRedEta y y'
    → ParRedEta (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))
                (DCC (,B' ((Fst B') (,B' x' y')) ((Snd B') (,B' x' y'))))
  | pi_eta          : (hn : IsPiCanon (DCC ((Π B C) x)) → False)
    → ParRedEta (DCC (B x)) A'
    → ParRedEta (DCC (C x)) B'
    → ParRedEta (DCC ((Π B C) x)) (DCC ((Π (`𝟙 A') (`𝟙 B')) ∗))
  | mkc_eta          : (hn : IsMkcCanon (DCC (,B x y)) → False)
    → ParRedEta B B'
    → ParRedEta x x'
    → ParRedEta y y'
    → ParRedEta (DCC (,B x y)) (DCC (,B' ((Fst B') (,B' x' y')) ((Snd B') (,B' x' y'))))
  | curr_quot_cong  : ParRedEta B B' → ParRedEta x x' → ParRedEta (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))) (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')))
  | curr_id_cong    : ParRedEta A A' → ParRedEta (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A)))) (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))))
  | refl_hole       : ParRedEta (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : ParRedEta (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : ParRedEta (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : ParRedEta (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : ParRedEta (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : ParRedEta (DCC ∗) (DCC ∗)
  | refl_bool       : ParRedEta (DCC 𝟚) (DCC 𝟚)
  | refl_true       : ParRedEta (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : ParRedEta (DCC 𝟘₂) (DCC 𝟘₂)
  | congr           : ParRedEta f f' → ParRedEta x x' → ParRedEta (DCC (f x)) (DCC (f' x'))
  | point₁          : (heq : point_arity e = 1)
    → ParRedEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → ParRedEta e (e.set_points ⟨#[x'], by simp [heq]⟩)
  | point₂          : (heq : point_arity e = 2)
    → ParRedEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → ParRedEta (e.points.get ⟨1, by simp [heq]⟩) y'
    → ParRedEta e (e.set_points ⟨#[x', y'], by simp [heq]⟩)
  | refl_point₃     : (heq : point_arity e = 3) → ParRedEta e e

open Dsl in
inductive DevelEta : Expr → Expr → Prop
  | quot            : DevelEta B B' → DevelEta x x' → DevelEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | id              : DevelEta A A' → DevelEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A'))) ∗))
  | double_arrow    : DevelEta A A'
    → DevelEta A₂ A₂'
    → DevelEta B₂ B₂'
    → DevelEta C₂ C₂'
    → DevelEta x₂ x₂'
    → DevelEta (DCC ((Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))) ∗))
             (DCC ((Π (`𝟙 A') (`𝟙 (Π (`A' (B₂' x₂')) (`A' (C₂' x₂'))))) ∗))
  | pi_cong         : DevelEta τ τ' → DevelEta A A' → DevelEta B B' → DevelEta (DCC (Π (`τ A) (`τ B))) (DCC (Π (`τ' A') (`τ' B')))
  | pi_eta          : (hn : IsPiCanon (DCC ((Π B C) x)) → False)
    → DevelEta (DCC (B x)) A'
    → DevelEta (DCC (C x)) B'
    → DevelEta (DCC ((Π B C) x)) (DCC ((Π (`𝟙 A') (`𝟙 B')) ∗))
  | mkc_eta          : (hn : IsMkcCanon (DCC (,B x y)) → False)
    → DevelEta B B'
    → DevelEta x x'
    → DevelEta y y'
    → DevelEta (DCC (,B x y)) (DCC (,B' ((Fst B') (,B' x' y')) ((Snd B') (,B' x' y'))))
  | mkc_cong        : DevelEta B B'
    → DevelEta B₂ B₂'
    → DevelEta B₃ B₃'
    → DevelEta B₄ B₄'
    → DevelEta B₅ B₅'
    → DevelEta x x'
    → DevelEta y y'
    → DevelEta (DCC (,B ((Fst B₂) (,B₃ x y)) ((Snd B₄) (,B₅ x y))))
                (DCC (,B' ((Fst B₂') (,B₃' x' y')) ((Snd B₄') (,B₅' x' y'))))
  | refl_hole       : DevelEta (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : DevelEta (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : DevelEta (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : DevelEta (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : DevelEta (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : DevelEta (DCC ∗) (DCC ∗)
  | refl_bool       : DevelEta (DCC 𝟚) (DCC 𝟚)
  | refl_true       : DevelEta (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : DevelEta (DCC 𝟘₂) (DCC 𝟘₂)
  | congr           : (IsEtaRedex (DCC (f x)) → False) → DevelEta f f' → DevelEta x x' → DevelEta (DCC (f x)) (DCC (f' x'))
  | point₁          : (IsEtaRedex e → False)
    → (heq : point_arity e = 1)
    → DevelEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → DevelEta e (e.set_points ⟨#[x'], by simp [heq]⟩)
  | point₂          : (IsEtaRedex e → False)
    → (heq : point_arity e = 2)
    → DevelEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → DevelEta (e.points.get ⟨1, by simp [heq]⟩) y'
    → DevelEta e (e.set_points ⟨#[x', y'], by simp [heq]⟩)
  | refl_point₃     : (heq : point_arity e = 3) → DevelEta e e

scoped syntax gen_dcc "→η" gen_dcc  : term
scoped syntax gen_dcc "⇒η" gen_dcc  : term
scoped syntax gen_dcc "↠η" gen_dcc  : term
scoped syntax gen_dcc "⇒η*" gen_dcc : term

open Dsl in
macro_rules
  | `(term| $A:gen_dcc →η $B:gen_dcc) => `(RedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ⇒η $B:gen_dcc) => `(ParRedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ↠η $B:gen_dcc) => `(Relation.ReflTransGen RedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ⇒η* $B:gen_dcc) => `(Relation.ReflTransGen ParRedEta (DCC $A) (DCC $B))

end Expr

namespace Relation

namespace ReflTransGen

open Expr
open Dsl

theorem congr_fun_eta (hr : f ↠η f') : (f x) ↠η (f' x) := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_fun hr))

theorem congr_arg_eta (hr : x ↠η x') : (f x) ↠η (f x') := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_arg hr))

open Dsl in
theorem pi_cong₀' (hrt₁ : τ ↠η τ') : (Π (`τ A) (`τ B)) ↠η (Π (`τ' A) (`τ' B)) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.pi_cong₀ hr)) a_ih

open Dsl in
theorem pi_cong₁' (hrt₁ : A ↠η A') : (Π (`τ A) (`τ B)) ↠η (Π (`τ A') (`τ B)) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.pi_cong₁ hr)) a_ih

open Dsl in
theorem pi_cong₂' (hrt₁ : B ↠η B') : (Π (`τ A) (`τ B)) ↠η (Π (`τ A) (`τ B')) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.pi_cong₂ hr)) a_ih

open Dsl in
theorem mkc_cong₁' (hrt₁ : B ↠η B') : (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))) ↠η (,B' ((Fst B') (,B' x y)) ((Snd B') (,B' x y))) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.mkc_cong₁ hr)) a_ih

open Dsl in
theorem mkc_cong₂' (hrt₁ : x ↠η x') : (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))) ↠η (,B ((Fst B) (,B x' y)) ((Snd B) (,B x' y))) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.mkc_cong₂ hr)) a_ih

open Dsl in
theorem mkc_cong₃' (hrt₁ : y ↠η y') : (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))) ↠η (,B ((Fst B) (,B x y')) ((Snd B) (,B x y'))) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.mkc_cong₃ hr)) a_ih

open Dsl in
theorem curr_quot_cong₁' (hrt : B ↠η B') : (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ↠η (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x)) := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.curr_quot_cong₁ hr)) a_ih

open Dsl in
theorem curr_quot_cong₂' (hrt : x ↠η x') : (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ↠η (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x')) := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.curr_quot_cong₂ hr)) a_ih

open Dsl in
theorem curr_id_cong₁' (hrt : A ↠η A') : (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ↠η (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))) := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.curr_id_cong hr)) a_ih

theorem point'_eta
  (hr  : #(((points e).get ⟨n, h⟩)) ↠η p') (hlt : point_arity e < 3 := by point_arity) : e ↠η #((e.set_points ((points e).set n p'))) := by
  induction hr with
  | refl =>
    have heq := get_set_point (p := ⟨n, h⟩) (e := e) (p' := e.points.get ⟨n, h⟩)
    have heq' := get_set_point' (p := ⟨n, h⟩) (e := e) rfl
    simp [heq']
    exact Relation.ReflTransGen.refl
  | tail hrt hr ih =>
    expose_names
    refine .trans ih ?_
    have heq := set_same_point_comp (e := e) (x := b) (p := ⟨n, h⟩) (y := c)
    have heq_b : b = ((e.set_points (e.points.set n b h)).points.get ⟨n, by simp [← congr_point_arr (p := ⟨n, h⟩), h]⟩) := by grind
    have hr' := RedEta.point n (by simp [← congr_point_arr (p := ⟨n, h⟩), hlt]) (by simp [← congr_point_arr (p := ⟨n, h⟩)]; exact h) (heq_b ▸ hr)
    simp [heq] at hr'
    exact .single hr'

set_option maxHeartbeats 100000000000 in
theorem mk_point'_eta
  {x y e : Expr}
  (hr : x ↠η y)
  (hn : n < point_arity e := by point_arity)
  (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (hlt : point_arity e < 3 := by point_arity)
  : e ↠η #((e.set_points ((points e).set n y))) := by
  match hr.cases_head with
  | .inl h =>
    cases h
    unfold point_arity at hn
    split at hn
    any_goals (grind)
  | .inr ⟨_, h₁, h₂⟩ =>
    cases heq
    have hr' := point'_eta hr
    exact hr'

theorem mk_point''_eta
  {x y e : Expr}
  (n : ℕ)
  (hr : x →η y := by assumption)
  (hn : n < point_arity e := by point_arity)
  (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (hlt : point_arity e < 3 := by point_arity)
  : e ↠η #((e.set_points ((points e).set n y))) := mk_point'_eta (.single hr)

end ReflTransGen

end Relation

namespace Expr

theorem ParRedEta.refl : A ⇒η A := by
  induction A
  <;> (
    constructor
    try (any_goals (assumption))
    try rfl)

theorem RedEta.to_par_red (h : A →η B) : A ⇒η B := by
  induction h
  case congr_fun a_ih =>
    exact .congr a_ih .refl
  case congr_arg a_ih =>
    exact .congr .refl a_ih
  any_goals (
    focus
    try (
      constructor
      <;> (first | exact .refl | assumption))
    done)
  case point e x' n hlt₁ hlt₂ hr a_ih =>
    let k := point_arity e
    match heq : k with
    | 0 =>
      change e.point_arity = 0 at heq
      simp [heq] at hlt₂
    | 1 =>
      change e.point_arity = 1 at heq
      simp [heq] at hlt₂
      cases hlt₂
      have heq : (e.set_points (e.points.set 0 x' hlt₂)) = e.set_points ⟨#[x'], by simp [heq]⟩ := by
        cases e
        any_goals cases_arity
        any_goals rfl
      exact (heq ▸ .point₁ (by assumption) (by assumption))
    | 2 =>
      change e.point_arity = 2 at heq
      simp [heq] at hlt₂
      interval_cases n
      · have heq : (e.set_points (e.points.set 0 x' (by simp_all))) = e.set_points ⟨#[x', e.points.get ⟨1, by simp_all⟩], by simp [heq]⟩ := by
          cases e
          any_goals cases_arity
          any_goals rfl
        exact (heq ▸ .point₂ (by assumption) (by assumption) .refl)
      · have heq : (e.set_points (e.points.set 1 x' (by simp_all))) = e.set_points ⟨#[e.points.get ⟨0, by simp_all⟩, x'], by simp [heq]⟩ := by
          cases e
          any_goals cases_arity
          any_goals rfl
        exact (heq ▸ .point₂ (by assumption) .refl (by assumption))
    | .succ (.succ (.succ k)) => grind

theorem ParRedEta.to_red_star (h : A ⇒η B) : A ↠η B := by
  induction h
  case quot ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · exact .single (by constructor)
    · apply Relation.ReflTransGen.congr_fun_eta
      · apply Relation.ReflTransGen.trans
        · exact ih₁.curr_quot_cong₁'
        · exact ih₂.curr_quot_cong₂'
  case id ih =>
    apply Relation.ReflTransGen.trans
    · exact .single (by constructor)
    · apply Relation.ReflTransGen.congr_fun_eta
      · exact ih.curr_id_cong₁'
  case double_arrow =>
    expose_names
    apply Relation.ReflTransGen.trans
    · exact .single (by constructor)
    · apply Relation.ReflTransGen.congr_fun_eta
      · apply Relation.ReflTransGen.trans
        · exact a_ih.pi_cong₁'
        · apply Relation.ReflTransGen.pi_cong₂'
          · apply Relation.ReflTransGen.trans
            · exact a_ih.pi_cong₀'
            · apply Relation.ReflTransGen.trans
              · exact a_ih_2.congr_fun_eta.pi_cong₁'
              · apply Relation.ReflTransGen.trans
                · exact a_ih_4.congr_arg_eta.pi_cong₁'
                · apply Relation.ReflTransGen.trans
                  · exact a_ih_3.congr_fun_eta.pi_cong₂'
                  · exact a_ih_4.congr_arg_eta.pi_cong₂'
  case pi_cong ih₁ ih₂ ih₃ =>
    expose_names
    apply Relation.ReflTransGen.trans
    · exact ih₁.pi_cong₀'
    · apply Relation.ReflTransGen.trans
      · exact ih₂.pi_cong₁'
      · exact ih₃.pi_cong₂'
  case mkc_cong ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
    · exact ih₁.mkc_cong₁'
    · apply Relation.ReflTransGen.trans
      · exact ih₂.mkc_cong₂'
      · exact ih₃.mkc_cong₃'
  case pi_eta hn hr₁ hr₂ ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · exact .single (by constructor; assumption)
    · apply Relation.ReflTransGen.trans
      · exact ih₁.pi_cong₁'.congr_fun_eta
      · exact ih₂.pi_cong₂'.congr_fun_eta
  case mkc_eta ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
    · exact .single (by constructor; assumption)
    · apply Relation.ReflTransGen.trans
      · exact ih₁.mkc_cong₁'
      · apply Relation.ReflTransGen.trans
        · exact ih₂.mkc_cong₂'
        · exact ih₃.mkc_cong₃'
  case curr_quot_cong ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · exact ih₁.curr_quot_cong₁'
    · exact ih₂.curr_quot_cong₂'
  case curr_id_cong ih =>
    · exact ih.curr_id_cong₁'
  any_goals (
    focus
    constructor
    done)
  case congr ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · exact ih₁.congr_fun_eta
    · exact ih₂.congr_arg_eta
  case point₁ e x' heq hr ih =>
    have heq : (e.set_points ⟨#[x'], by simp [heq]⟩) = e.set_points (e.points.set 0 x') := by
      cases e
      any_goals (cases_arity)
      any_goals rfl
    exact heq ▸ (ih.mk_point'_eta (n := 0))
  case point₂ e x' y' heq hr₁ hr₂ ih₁ ih₂ =>
    have heq : (e.set_points ⟨#[x', y'], by simp [heq]⟩) = (e.set_points (e.points.set 0 x')).set_points ((e.set_points (e.points.set 0 x')).points.set (h := by simp [← congr_point_arr (e := e) (p := ⟨0, by simp [heq]⟩), heq]) 1 y') := by
      cases e
      any_goals (cases_arity)
      any_goals dcc_simp
    exact heq ▸ (.trans (ih₁.mk_point'_eta (n := 0)) (ih₂.mk_point'_eta (n := 1) (heq := get_unset_point (fun h => by cases h))))

end Expr

/-namespace Expr

open Dsl in
inductive IsEtaReductFn : Expr → Type
  | quot : IsEtaReductFn (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)))
  | id   : IsEtaReductFn (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))))

open Dsl in
inductive IsEtaReduct : Expr → Type
  | quot : IsEtaReduct (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗))
  | id   : IsEtaReduct (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗))

open Dsl in
inductive IsEtaRedex : Expr → Type
  | quot : IsEtaRedex (DCC (`B x))
  | id   : IsEtaRedex (DCC (Id A))

def is_eta_reduct (e : Expr) : Option (IsEtaReduct e) :=
  open Dsl in match e with
  | (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B₂)) _x)) ∗)) =>
    if heq : B₂ = B then
      heq ▸ .some .quot
    else .none
  | (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A₂))) ∗)) =>
    if heq : A₂ = A then
      heq ▸ .some .id
    else .none
  | _ => .none

def is_eta_reduct_fn (e : Expr) : Option (IsEtaReductFn e) :=
  open Dsl in match e with
  | (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B₂)) _x))) =>
    if heq : B₂ = B then
      heq ▸ .some .quot
    else .none
  | (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A₂)))) =>
    if heq : A₂ = A then
      heq ▸ .some .id
    else .none
  | _ => .none

def is_eta_redex (e : Expr) : Option (IsEtaRedex e) :=
  open Dsl in match e with
  | DCC (Id A) | DCC (`B x) => .some (by constructor)
  | _ => .none

instance : View IsEtaReduct where
  view := is_eta_reduct

instance : View IsEtaReductFn where
  view := is_eta_reduct_fn

instance : View IsEtaRedex where
  view := is_eta_redex

/-
η-expansion with (Λ

Be careful not to run this twice. This will blow up infinitely
without proper bounds, so normal forms are defined explicitly.
-/
open Dsl in
inductive RedEta : Expr → Expr → Prop
  | quot            : RedEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗))
  | id              : RedEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗))
  | point           : (n : ℕ)
    → (h  : n < point_arity e)
    → (hn : IsEtaRedex (e.points.get ⟨n, h⟩) → False)
    → RedEta ((points e).get ⟨n, h⟩) p'
    → RedEta e (e.set_points ((points e).set n p'))
  | point'          : (n : ℕ)
    → (h   : n < point_arity e)
    → (heq : IsEtaRedex (e.points.get ⟨n, h⟩))
    → (j   : ℕ)
    → (hlt : j < point_arity (e.points.get ⟨n, h⟩))
    → RedEta (((points e).get ⟨n, h⟩).points.get ⟨j, hlt⟩) p'
    → RedEta e (e.set_points ((points e).set n ((e.points.get ⟨n, h⟩).set_points ((e.points.get ⟨n, h⟩).points.set j p'))))
  | congr_fun       : RedEta f f' → RedEta (DCC (f x)) (DCC (f' x))
  | congr_arg       : RedEta x x' → RedEta (DCC (f x)) (DCC (f x'))

open Dsl in
inductive ParRedEta : Expr → Expr → Prop
  | quot            : ParRedEta B B' → ParRedEta x x' → ParRedEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | id              : ParRedEta A A' → ParRedEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A'))) ∗))
  | point₁          : (heq : point_arity e = 1)
    → (hn : IsEtaRedex (e.points.get ⟨0, by simp [heq]⟩) → False)
    → ParRedEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → ParRedEta e (e.set_points ⟨#[x'], by simp [heq]⟩)
  | point₁a         : (heq : point_arity e = 1)
    → (h : IsEtaRedex (e.points.get ⟨0, by simp [heq]⟩))
    → RedEta (((points e).get ⟨0, by simp [heq]⟩).points.get ⟨j, hlt⟩) p'
  | point₂          : (IsEtaReductFn e → False)
    → (heq : point_arity e = 2)
    → ParRedEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → ParRedEta (e.points.get ⟨1, by simp [heq]⟩) y'
    → ParRedEta e (e.set_points ⟨#[x', y'], by simp [heq]⟩)
  | point₃          : (IsEtaReductFn e → False)
    → (heq : point_arity e = 3)
    → ParRedEta (e.points.get ⟨0, by simp [heq]⟩) x'
    → ParRedEta (e.points.get ⟨1, by simp [heq]⟩) y'
    → ParRedEta (e.points.get ⟨2, by simp [heq]⟩) z'
    → ParRedEta e (e.set_points ⟨#[x', y', z'], by simp [heq]⟩)
  | refl_hole       : ParRedEta (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : ParRedEta (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : ParRedEta (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : ParRedEta (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : ParRedEta (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : ParRedEta (DCC ∗) (DCC ∗)
  | refl_bool       : ParRedEta (DCC 𝟚) (DCC 𝟚)
  | refl_true       : ParRedEta (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : ParRedEta (DCC 𝟘₂) (DCC 𝟘₂)
  | congr           : ParRedEta f f' → ParRedEta x x' → ParRedEta (DCC (f x)) (DCC (f' x'))
  | congr_quot      : ParRedEta B B' → ParRedEta x x' → ParRedEta (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | congr_id        : ParRedEta A A' → ParRedEta (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗)) (DCC ((Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))) ∗))

open Dsl in
inductive Devel : Expr → Expr → Prop
  | quot            : Devel B B' → Devel x x' → Devel (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | id              : Devel A A' → Devel (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A'))) ∗))
  | point₁          : (hn : IsEtaRedex e → False)
    → (IsEtaReductFn e → False)
    → (heq : point_arity e = 1) → Devel (e.points.get ⟨0, by simp [heq]⟩) x' → Devel e (e.set_points ⟨#[x'], by simp [heq]⟩)
  | point₂          : (hn : IsEtaRedex e → False)
    → (IsEtaReductFn e → False)
    → (heq : point_arity e = 2)
    → Devel (e.points.get ⟨0, by simp [heq]⟩) x'
    → Devel (e.points.get ⟨1, by simp [heq]⟩) y'
    → Devel e (e.set_points ⟨#[x', y'], by simp [heq]⟩)
  | point₃          : (hn : IsEtaRedex e → False)
    → (IsEtaReductFn e → False)
    → (heq : point_arity e = 3)
    → Devel (e.points.get ⟨0, by simp [heq]⟩) x'
    → Devel (e.points.get ⟨1, by simp [heq]⟩) y'
    → Devel (e.points.get ⟨2, by simp [heq]⟩) z'
    → Devel e (e.set_points ⟨#[x', y', z'], by simp [heq]⟩)
  | refl_hole       : Devel (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : Devel (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : Devel (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : Devel (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : Devel (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : Devel (DCC ∗) (DCC ∗)
  | refl_bool       : Devel (DCC 𝟚) (DCC 𝟚)
  | refl_true       : Devel (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : Devel (DCC 𝟘₂) (DCC 𝟘₂)
  | congr           : Devel f f' → Devel x x' → Devel (DCC (f x)) (DCC (f' x'))
  | congr_quot      : Devel B B' → Devel x x' → Devel (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))) (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')))
  | congr_id        : Devel A A' → Devel (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A)))) (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))))

scoped syntax gen_dcc "→η" gen_dcc  : term
scoped syntax gen_dcc "⇒η" gen_dcc  : term
scoped syntax gen_dcc "↠η" gen_dcc  : term
scoped syntax gen_dcc "⇒η*" gen_dcc : term

open Dsl in
macro_rules
  | `(term| $A:gen_dcc →η $B:gen_dcc) => `(RedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ⇒η $B:gen_dcc) => `(ParRedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ↠η $B:gen_dcc) => `(Relation.ReflTransGen RedEta (DCC $A) (DCC $B))
  | `(term| $A:gen_dcc ⇒η* $B:gen_dcc) => `(Relation.ReflTransGen ParRedEta (DCC $A) (DCC $B))

open Dsl in
theorem RedEta.inv_quot (hr : A →η A') (heq : A' = (DCC (`B x))) : (∃ B₀, A = (DCC (`B₀ x))) ∨ (∃ x₀, A = (DCC (`B x₀))) := by
  induction hr
  any_goals (cases heq)
  case point =>
    expose_names
    cases e
    any_goals (cases heq)
    dsimp [point_arity] at h_1
    interval_cases n
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

open Dsl in
theorem RedEta.inv_id (hr : A →η A') (heq : A' = (DCC (Id τ))) : ∃ τ₀, A = (DCC (Id τ₀)) := by
  induction hr
  any_goals (cases heq)
  case point =>
    expose_names
    cases e
    any_goals (cases heq)
    dsimp [point_arity] at h_1
    interval_cases n
    · exact ⟨_, rfl⟩

def RedEta.inv_quot_reduct'
  (hr : A →η A')
  (heq : A' = (open Dsl in (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)))))
  : (PLift (A = (open Dsl in (DCC (`B x)))))
   ⊕ (Σ' (A₀ B₀ x₀ : Expr), A = (open Dsl in (DCC (Λ A₀ B₀ x₀)))) := by
  cases A'
  case curr =>
    cases heq
    cases A
    case quot =>
      exact .inl ⟨by cases hr⟩
    case curr =>
      expose_names
      exact .inr ⟨_, _, _, rfl⟩
    all_goals (exact False.elim (nomatch hr))
  all_goals (cases heq)

def RedEta.inv_id_reduct'
  (hr : A →η A')
  (heq : A' = (open Dsl in (DCC (Λ 𝟙 (`𝟙 τ) (Snd (`𝟙 τ))))))
  : (PLift (A = (open Dsl in (DCC (Id τ)))))
   ⊕ (Σ' (A₀ B₀ x₀ : Expr), A = (open Dsl in (DCC (Λ A₀ B₀ x₀)))) := by
  cases A'
  case curr =>
    cases heq
    cases A
    case quot =>
      exact .inl ⟨by cases hr⟩
    case curr =>
      expose_names
      exact .inr ⟨_, _, _, rfl⟩
    all_goals (exact False.elim (nomatch hr))
  all_goals (cases heq)

open Dsl in
theorem RedEta.inv_quot_reduct
  (hr : A →η A')
  (heq : A' = (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))))
  : A = (DCC (`B x))
   ∨ (∃ A₀, A = (DCC (Λ A₀ (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))))
   ∨ (∃ B₀, A = (DCC (Λ 𝟙 B₀ (`(Σ 𝟙 (`𝟙 B)) x))))
   ∨ (∃ x₀, A = (DCC (Λ 𝟙 (`𝟙 B) x₀))):= by
  cases hr
  any_goals (cases heq)
  case point hn _ _  =>
    cases A
    any_goals (cases heq)
    · expose_names
      dsimp [point_arity] at h
      interval_cases n
      · cases heq
        exact .inr (.inl ⟨_, rfl⟩)
      · cases heq
        exact .inr (.inr (.inl ⟨_, rfl⟩))
      · cases heq
        exact .inr (.inr (.inr ⟨_, rfl⟩))
  case refl =>
    expose_names
    exact .inr (.inr (.inr ⟨_, rfl⟩))

open Dsl in
theorem RedEta.inv_id_reduct (hr : A →η A') (heq : A' = (DCC (Λ 𝟙 (`𝟙 τ) (Snd (`𝟙 τ)))))
  : A = (DCC (Id τ))
   ∨ (∃ A₀, A = (DCC (Λ A₀ (`𝟙 τ) (Snd (`𝟙 τ)))))
   ∨ (∃ B₀, A = (DCC (Λ 𝟙 B₀ (Snd (`𝟙 τ)))))
   ∨ (∃ x₀, A = (DCC (Λ 𝟙 (`𝟙 τ) x₀))) := by
  cases hr
  any_goals (cases heq)
  case point hn _ _  =>
    cases A
    any_goals (cases heq)
    · expose_names
      dsimp [point_arity] at h
      interval_cases n
      · cases heq
        exact .inr (.inl ⟨_, rfl⟩)
      · cases heq
        exact .inr (.inr (.inl ⟨_, rfl⟩))
      · cases heq
        exact .inr (.inr (.inr ⟨_, rfl⟩))

/-def RedEta.inv_reduct_fn (hr : A →η A') (hf : IsEtaReductFn A') : IsEtaRedex A := by
  cases hf with
  | quot =>
    match hr.inv_quot_reduct' rfl with
    | .inl ⟨heq⟩ => exact heq ▸ (by constructor)
    | .inr ⟨_, _, _, heq⟩ =>
      sorry
  | id =>
    sorry-/

end Expr

namespace Relation

namespace ReflTransGen

open Expr
open Dsl

theorem inv_quot_eta (hr : A ↠η A') (heq : A' = (DCC (`B x))) : ∃ B₀ x₀, A = (DCC (`B₀ x₀)) := by
  induction hr generalizing B x with
  | refl => exact ⟨_, _, heq⟩
  | tail hrt hr a_ih =>
    match hr.inv_quot heq with
    | .inl ⟨_, heq⟩
    | .inr ⟨_, heq⟩ => exact a_ih heq

theorem inv_id_eta (hr : A ↠η A') (heq : A' = (DCC (Id τ))) : ∃ τ₀, A = (DCC (Id τ₀)) := by
  induction hr generalizing τ with
  | refl => exact ⟨_, heq⟩
  | tail hrt hr a_ih =>
    have ⟨_, h⟩ := hr.inv_id heq
    exact a_ih h

end ReflTransGen

end Relation

/-namespace Expr

theorem RedEta.not_eta_fn_closed_point
  (n   : ℕ)
  (hlt : n < point_arity e)
  (hn  : IsEtaReductFn e → False)
  (hr  : #(e.points.get ⟨n, hlt⟩) →η x') : IsEtaReductFn (e.set_points (e.points.set n x')) → False := by
  
  sorry

end Expr-/

namespace Relation

namespace ReflTransGen

open Expr

theorem congr_fun_eta (hr : f ↠η f') : (f x) ↠η (f' x) := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_fun hr))

theorem congr_arg_eta (hr : x ↠η x') : (f x) ↠η (f x') := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_arg hr))

theorem point'
  (hn : IsEtaReductFn e → False)
  (hr : #(((points e).get ⟨n, h⟩)) ↠η p') : e ↠η #((e.set_points ((points e).set n p'))) := by
  induction hr with
  | refl =>
    have heq := get_set_point (p := ⟨n, h⟩) (e := e) (p' := e.points.get ⟨n, h⟩)
    have heq' := get_set_point' (p := ⟨n, h⟩) (e := e) rfl
    simp [heq']
    exact Relation.ReflTransGen.refl
  | tail hrt hr ih =>
    expose_names
    refine .trans ih ?_
    have heq := set_same_point_comp (e := e) (x := b) (p := ⟨n, h⟩) (y := c)
    have heq_b : b = ((e.set_points (e.points.set n b h)).points.get ⟨n, by grind⟩) := by grind
    have hr' := RedEta.point (by sorry) n (by grind) (heq_b ▸ hr)
    simp [heq] at hr'
    exact .single hr'

set_option maxHeartbeats 100000000000 in
theorem mk_point'
  {x y e : Expr}
  (hr : Relation.ReflTransGen Red x y)
  (hn : n < point_arity e := by point_arity)
  (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl))
  : Relation.ReflTransGen Red e (e.set_points ((points e).set n y)) := by
  match hr.cases_head with
  | .inl h =>
    cases h
    unfold point_arity at hn
    split at hn
    any_goals (grind)
  | .inr ⟨_, h₁, h₂⟩ =>
    cases heq
    have hr' := point' hr
    exact hr'

theorem mk_point''
  {x y e : Expr}
  (n : ℕ)
  (hr : Red x y := by assumption)
  (hn : n < point_arity e := by point_arity)
  (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl))
  : Relation.ReflTransGen Red e (e.set_points ((points e).set n y)) := mk_point' (.single hr)

end ReflTransGen

end Relation

theorem ParRedEta.refl : A ⇒η A := by
  

theorem RedEta.to_par (h : A →η B) : A ⇒η B := by
  induction h
  · constructor
  sorry

theorem ParRedEta.to_eta_star (h : A ⇒η B) : A ↠η B := by
  sorry

end Expr-/
