import Dcc.Ast
import Dcc.Ast.View
import Dcc.Ast.Points
import Dcc.Relation
import Dcc.Nonlinear.Size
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
inductive ViewCurrReduct : Expr → Type where
  | quot : ViewCurrReduct (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')))
  | id   : ViewCurrReduct (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))))

def view_curr_reduct (e : Expr) : Option (ViewCurrReduct e) :=
  open Dsl in match e with
  | (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B'₂)) x'))) =>
    if heq : B'₂ = B' then heq ▸ .some (by constructor) else .none
  | (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A₂')))) =>
    if heq : A₂' = A' then heq ▸ .some (by constructor) else .none
  | _ => .none

instance : View ViewCurrReduct where
  view := view_curr_reduct

open Dsl in
inductive ViewMkc : Expr → Type where
  | mk : ViewMkc (DCC (,B x y))
deriving Repr

open Dsl in
inductive ViewPi₀ : Expr → Type where
  | mk : ViewPi₀ (DCC (Π B C))
deriving Repr

def view_pi₀ (e : Expr) : Option (ViewPi₀ e) :=
  open Dsl in match e with
  | (DCC (Π _B _C)) => .some .mk
  | _ => .none

def view_mkc (e : Expr) : Option (ViewMkc e) :=
  open Dsl in match e with
  | (DCC (,_B _x _y)) => .some .mk
  | _ => .none

instance : View ViewPi₀ where
  view := view_pi₀

instance : View ViewMkc where
  view := view_mkc

def no_pi₁ (heq : point_arity e = 1) : ViewPi₀ e → False := by
  intro h
  cases h; cases_arity

theorem view_pi_closed_set_points (hn : ViewPi₀ e → False) : ViewPi₀ (e.set_points (e.points.set n x' (h := hlt))) → False := by
  cases e
  any_goals (
    focus
    try (
      intro h
      dcc_simp [point_arity] at hlt
      first
      | (
        interval_cases n
        any_goals (
          dcc_simp at h
          cases h))
      | (
        cases hlt
        any_goals (
          dcc_simp at h
          cases h)))
    done)
  any_goals (grind [point_arity])
  case pi => exact (hn (by constructor)).elim

theorem view_pi_closed₂ (hn : ViewPi₀ e → False) : ViewPi₀ (e.set_points ⟨#[x', y'], hlt⟩) → False := by
  simp at hlt
  cases e
  any_goals (simp [point_arity] at hlt)
  any_goals (
    dcc_simp
    intro h
    cases h)
  case pi.mk => exact (hn (by constructor)).elim

open Dsl in
inductive IsPiCanon : Expr → Type
  | mk : IsPiCanon (DCC ((Π ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) A)) ∗) ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) B)) ∗)) ∗))

open Dsl in
inductive IsPiCanonFn : Expr → Type
  | mk : IsPiCanonFn (DCC (Π ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) A)) ∗) ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) B)) ∗)))

open Dsl in
inductive IsDoubleArrow : Expr → Type
  | mk : IsDoubleArrow (DCC (Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂)))))

open Dsl in
inductive IsMkcCanon : Expr → Type
  | mk : IsMkcCanon (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y))))

@[dcc_rel]
def is_pi_canon (e : Expr) : Option (IsPiCanon e) :=
  open Dsl in match e with
  | (DCC ((Π ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) A)) ∗) ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) B)) ∗)) ∗)) =>
     .some (by constructor)
  | _ => .none

@[dcc_rel]
def is_pi_canon_fn (e : Expr) : Option (IsPiCanonFn e) :=
  open Dsl in match e with
  | (DCC (Π ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) A)) ∗) ((Λ 𝟙 (`𝟙 𝟙) (`(Σ 𝟙 (`𝟙 𝟙)) B)) ∗))) =>
     .some (by constructor)
  | _ => .none

@[dcc_rel]
def is_double_arrow (e : Expr) : Option (IsDoubleArrow e) :=
  open Dsl in match e with
  | (DCC (Π (`𝟙 A) (`𝟙 (`A₂ ((Π B₂ C₂) x₂))))) => .some (by constructor)
  | _ => .none

@[dcc_rel]
def is_mkc_canon (e : Expr) : Option (IsMkcCanon e) :=
  open Dsl in match e with
  | (DCC (,B ((Fst B₂) (,B₃ x y)) ((Snd B₄) (,B₅ x₂ y₂)))) =>
    if heq : (DCC (,B ((Fst B₂) (,B₃ x y)) ((Snd B₄) (,B₅ x₂ y₂)))) = (DCC (,B ((Fst B) (,B x y)) ((Snd B) (,B x y)))) then
      heq ▸ .some (by constructor)
    else .none
  | _ => .none

instance : View IsPiCanon where
  view := is_pi_canon

instance : View IsPiCanonFn where
  view := is_pi_canon_fn

instance : View IsDoubleArrow where
  view := is_double_arrow

instance : View IsMkcCanon where
  view := is_mkc_canon

open Dsl in
inductive IsEtaRedex : Expr → Type
  | quot         : IsEtaRedex (DCC (`B x))
  | id           : IsEtaRedex (DCC (Id A))

@[dcc_rel]
def is_eta_redex (e : Expr) : Option (IsEtaRedex e) :=
  open Dsl in match e with
  | (DCC (`B x))
  | (DCC (Id A)) => .some (by constructor)
  | _ => .none

open Dsl in
@[dcc_rel]
def IsEtaRedex.complete (h : IsEtaRedex e) : is_eta_redex e = .some h := by
  cases h
  case quot | id => simp [is_eta_redex]

instance : View IsEtaRedex := ⟨is_eta_redex, IsEtaRedex.complete⟩

open Dsl in
inductive RedEta     : Expr → Expr → Prop
  | quot             : RedEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x)) ∗))
  | id               : RedEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A))) ∗))
  | mkc_cong₁        : RedEta B B' → RedEta (DCC (,B x y)) (DCC (,B' x y))
  | mkc_cong₂        : RedEta x x' → RedEta (DCC (,B x y)) (DCC (,B x' y))
  | mkc_cong₃        : RedEta y y' → RedEta (DCC (,B x y)) (DCC (,B x y'))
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
  | mkc_cong        : ParRedEta B B'
    → ParRedEta x x'
    → ParRedEta y y'
    → ParRedEta (DCC (,B x y)) (DCC (,B' x' y'))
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
  | refl_point₃     : (hn₁ : ViewMkc e → False)
    → (hn₂ : ViewCurrReduct e → False)
    → (heq : point_arity e = 3) → ParRedEta e e

/-
A β-reduction ended up in it somehow???? not sure.
from Λ, somewhere. It was introduced by the development, somehow
-/

open Dsl in
inductive DevelEta : Expr → Expr → Prop
  | quot            : DevelEta B B' → DevelEta x x' → DevelEta (DCC (`B x)) (DCC ((Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')) ∗))
  | id              : DevelEta A A' → DevelEta (DCC (Id A)) (DCC ((Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))) ∗))
  | curr_quot_cong  : DevelEta B B' → DevelEta x x' → DevelEta (DCC (Λ 𝟙 (`𝟙 B) (`(Σ 𝟙 (`𝟙 B)) x))) (DCC (Λ 𝟙 (`𝟙 B') (`(Σ 𝟙 (`𝟙 B')) x')))
  | curr_id_cong    : DevelEta A A' → DevelEta (DCC (Λ 𝟙 (`𝟙 A) (Snd (`𝟙 A)))) (DCC (Λ 𝟙 (`𝟙 A') (Snd (`𝟙 A'))))
  | mkc_cong        : DevelEta B B' → DevelEta x x' → DevelEta y y'
    → DevelEta (DCC (,B x y)) (DCC (,B' x' y'))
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
  | refl_point₃     : (hn₁ : ViewMkc e → False)
    → (hn₂ : ViewCurrReduct e → False)
    → (heq : point_arity e = 3)
    → DevelEta e e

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
theorem pi_cong₁' (hrt₁ : B ↠η B') : (Π B C) ↠η (Π B' C) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.point (n := 0) (by point_arity) (by point_arity) hr)) a_ih

open Dsl in
theorem pi_cong₂' (hrt₁ : C ↠η C') : (Π B C) ↠η (Π B C') := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.point (n := 1) (by point_arity) (by point_arity) hr)) a_ih

open Dsl in
theorem mkc_cong₁' (hrt₁ : B ↠η B') : (,B x y) ↠η (,B' x y) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.mkc_cong₁ hr)) a_ih

open Dsl in
theorem mkc_cong₂' (hrt₁ : x ↠η x') : (,B x y) ↠η (,B x' y) := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hr hrt a_ih =>
    exact .trans (.single (.mkc_cong₂ hr)) a_ih

open Dsl in
theorem mkc_cong₃' (hrt₁ : y ↠η y') : (,B x y) ↠η (,B x y') := by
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
  induction heq : A
  case app f x ih₁ ih₂ =>
    have hlt₁ : literal_size f < literal_size (DCC (f x)) := by
      have x_pos := literal_size_pos (e := x)
      match heq_x : literal_size x with
      | .zero | .succ _n => grind
    have hlt₂ : literal_size x < literal_size (DCC (f x)) := by
      have f_pos := literal_size_pos (e := f)
      match heq_f : literal_size f with
      | .zero | .succ _n => grind
    constructor
    <;> exact .refl
  case pi B C ih₁ ih₂ =>
    vars_decreasing [B, C] in A with [heq]
    constructor
    <;> (first | exact .refl | rfl)
  any_goals (
    focus
    try (
      cases heq
      constructor
      try (any_goals (assumption))
      try rfl)
    done)
  any_goals (
    focus
    try (
      vars_decreasing [A.points.get ⟨0, by grind⟩, A.points.get ⟨1, by grind⟩, A.points.get ⟨2, by grind⟩, A.points.get ⟨3, by grind⟩] in A with [heq]
      constructor
      any_goals (exact ParRedEta.refl)
      try (any_goals (rfl))))
  case curr =>
    expose_names
    match heq : (a.curr a_1 a_2), View.view' (r := ViewCurrReduct) (a.curr a_1 a_2) with
    | _, .inl .quot =>
      expose_names
      vars_decreasing [a_1, a_3, a_4] in A with [heq, heq_1]
      apply ParRedEta.curr_quot_cong
      <;> exact .refl
    | _, .inl .id =>
      expose_names
      vars_decreasing [a, a_2, a_1, a_3] in A with [heq, heq_1]
      apply ParRedEta.curr_id_cong; exact .refl
    | _, .inr h =>
      exact ParRedEta.refl_point₃ (heq ▸ (fun h => by cases h)) h.1 (heq.symm ▸ by simp [point_arity])
  any_goals (
    constructor
    · intro h; cases h
    · intro h; cases h
    · rfl)
termination_by A.literal_size

theorem RedEta.to_par_red (h : A →η B) : A ⇒η B := by
  induction h
  case mkc_cong₁ =>
    constructor
    any_goals (assumption)
    any_goals (exact .refl)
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
  case mkc_cong ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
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

namespace Relation

namespace ReflTransGen

open Expr

theorem to_par_red_eta (h : A ↠η B) : A ⇒η* B := by
  induction h using head_induction_on with
  | refl =>
    exact .refl
  | head hr hrt a_ih =>
    have hr' := hr.to_par_red
    exact .trans (.single hr') a_ih

theorem to_red_eta (h : A ⇒η* B) : A ↠η B := by
  induction h using head_induction_on with
  | refl =>
    exact .refl
  | head hr hrt a_ih =>
    have hr' := hr.to_red_star
    exact .trans hr' a_ih

end ReflTransGen

end Relation

namespace Expr

scoped syntax "*η" gen_dcc+ : term

macro_rules
  | `(term| *η $A:gen_dcc $B:gen_dcc) => `(DevelEta (DCC $A) (DCC $B))

def DevelEta.literal_size (A x x' : Expr) (_h : *η x x') (hlt : x.literal_size < A.literal_size := by cases_lit_size *) : x.literal_size < A.literal_size := hlt

open Dsl in
set_option maxHeartbeats 100000000000 in
theorem ParRedEta.triangle (hr : A ⇒η B) (h_devel : *η A A') : B ⇒η A' := by
  match heq : hr with
  | .refl_hole
  | .refl_subst
  | .refl_sort
  | .refl_bot
  | .refl_bool
  | .refl_true
  | .refl_false
  | .refl_tintro
  | .refl_top =>
    cases h_devel
    any_goals (cases_arity)
    any_goals (constructor)
  | .congr h₁ h₂ =>
    expose_names
    have hlt₁ : literal_size f < literal_size (DCC (f x)) := by
      have x_pos := literal_size_pos (e := x)
      match heq_x : literal_size x with
      | .zero | .succ _n => grind
    have hlt₂ : literal_size x < literal_size (DCC (f x)) := by
      have f_pos := literal_size_pos (e := f)
      match heq_f : literal_size f with
      | .zero | .succ _n => grind
    cases_and_arity h_devel
    · constructor
      <;> exact ParRedEta.triangle (by assumption) (by assumption)
  | .refl_point₃ hn₁ hn₂ heq =>
    expose_names
    cases_and_arity h_devel
    any_goals (
      focus
      try (
        refine False.elim ?_
        first
        | (
          apply hn₁
          constructor)
        | (
          apply hn₂
          constructor))
      done)
    case point₁ heq' _ | point₂ heq' _ _ => cases heq'.symm.trans heq_1
    case refl_point₃ => exact .refl
  | .curr_id_cong h₁
  | .curr_quot_cong h₁ h₂ =>
    cases h_devel
    any_goals (cases_arity)
    · assert_dec_vars on (DevelEta _ _) using DevelEta.literal_size at A
      constructor
      <;> exact ParRedEta.triangle (by assumption) (by assumption)
    case refl_point₃ hn₁ hn₂ =>
      exact (hn₂ (by constructor)).elim
  | .mkc_cong h₁ h₂ h₃ =>
    cases h_devel
    any_goals (cases_arity)
    case refl_point₃ hn₁ hn₂ =>
      exact (hn₁ (by constructor)).elim
    case mkc_cong =>
      expose_names
      assert_dec_vars on (DevelEta _ _) using DevelEta.literal_size at A
      constructor
      <;> exact ParRedEta.triangle (by assumption) (by assumption)
  | .id h₁ | .quot h₁ h₂ =>
    cases h_devel
    any_goals (cases_arity)
    any_goals (
      intro_matching (IsEtaRedex _ → False) with hn
      exact False.elim (no_view_sound (hn := hn.x0)))
    case _ =>
      assert_dec_vars on (DevelEta _ _) using DevelEta.literal_size at A
      constructor
      · constructor
        any_goals (exact ParRedEta.triangle (by assumption) (by assumption))
      · exact .refl
  | .point₁ heq hr₁ =>
    cases h_devel
    case id =>
      assert_dec_vars on (DevelEta _ _) using DevelEta.literal_size at A
      constructor
      · exact ParRedEta.triangle (by assumption) (by assumption)
    case point₂ | refl_point₃ =>
      expose_names
      cases heq_1.symm.trans heq_2
    case point₁ =>
      expose_names
      have heq : (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).point_arity = A.point_arity := (lem_set_points₂_point_ar rfl (heq_1 ▸ rfl)).symm
      have h_ar_pos : 0 < point_arity A := heq_1 ▸ Nat.zero_lt_one
      have hlt : 0 < (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).point_arity := by simp [heq, heq_1]
      have heq₂ : x' = (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).points.get ⟨0, hlt⟩ := lem_get_points₁ heq_1
      have heq_ar_trans : #[(A.set_points ⟨#[x'], heq_2.symm⟩).points.get ⟨0, hlt⟩].size = A.point_arity := by simp [heq_1]
      have heq₃ : (A.set_points ⟨#[(A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).points.get ⟨0, hlt⟩], heq_ar_trans⟩).point_arity = A.point_arity :=
        (lem_set_points₂_point_ar rfl heq_ar_trans).symm
      have hlt : literal_size (A.points.get ⟨0, h_ar_pos⟩) < literal_size A := point_literal_size_lt 0 h_ar_pos
      have h := ParRedEta.point₁ (e := (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩)) (heq.trans heq_1) (ParRedEta.triangle (heq₂ ▸ hr₁) (by assumption))
      have heq₃ : ((A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).set_points ⟨#[x'_1], (heq.trans heq_1).symm⟩) = A.set_points ⟨#[x'_1], heq_1.symm⟩ :=
        set_points_twice heq_1 rfl rfl
      exact (heq₃ ▸ h)
    any_goals (cases_arity)
  | .point₂ heq hr₁ hr₂ =>
    cases h_devel
    case point₁ =>
      expose_names
      cases heq_1.symm.trans heq_2
    case point₂ =>
      expose_names
      have heq : (A.set_points ⟨#[x', y'], by simp [heq_1]⟩).point_arity = A.point_arity := (lem_set_points₂_point_ar rfl (heq_1 ▸ rfl)).symm
      have heq₂ : x' = (A.set_points ⟨#[x', y'], by simp [heq_1]⟩).points.get ⟨0, by simp [heq, heq_1]⟩ := lem_get_points₂₁ heq_1
      have heq₃ : y' = (A.set_points ⟨#[x', y'], by simp [heq_1]⟩).points.get ⟨1, by simp [heq, heq_1]⟩ := lem_get_points₂₂ heq_1
      have heq_size : #[x', y'].size = A.point_arity := by rw [heq_1]; rfl
      have heq₄ : (A.set_points ⟨#[(A.set_points ⟨#[x', y'], heq_size⟩).points.get ⟨0, by simp [heq, heq_1]⟩, (A.set_points ⟨#[x', y'], heq_size⟩).points.get ⟨1, by simp [heq, heq_1]⟩], by simp [heq_1]⟩).point_arity = A.point_arity :=
        (lem_set_points₂_point_ar rfl (by simp [heq_1])).symm
      have hlt₁ : literal_size (A.points.get ⟨0, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 0 (by rw [heq_1]; simp)
      have hlt₂ : literal_size (A.points.get ⟨1, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 1 (by rw [heq_1]; simp)
      have h := ParRedEta.point₂ (e := (A.set_points ⟨#[x', y'], by simp [heq_1]⟩)) (by simp [heq, heq_1])
        (ParRedEta.triangle (heq₂ ▸ hr₁) (by assumption))
        (ParRedEta.triangle (heq₃ ▸ hr₂) (by assumption))
      have heq₅ : ((A.set_points ⟨#[x', y'], by simp [heq_1]⟩).set_points ⟨#[x'_1, y'_1], by simp [heq, heq_1]⟩) = A.set_points ⟨#[x'_1, y'_1], by simp [heq_1]⟩ := lem_set_points₂_eq heq_1
      exact (heq₅ ▸ h)
    any_goals (cases_arity)
    case quot =>
      assert_dec_vars on (DevelEta _ _) using DevelEta.literal_size at A
      constructor
      any_goals (exact ParRedEta.triangle (by assumption) (by assumption))
    case refl_point₃ =>
      expose_names
      cases heq_1.symm.trans heq_2
termination_by (literal_size A, literal_size B)

def devel_eta (e : Expr) : Σ' (e' : Expr), *η e e' :=
  open Dsl in match e.cases_point_arity' with
  | .inl ⟨heq⟩ =>
    match e, has_no_points e heq with
    | (DCC (hole _n)), .hole
    | (DCC (Subst _A _x)), .subst
    | (DCC (Sort u)), .sort
    | (DCC 𝟙), .top
    | (DCC 𝟘), .bot
    | (DCC ∗), .tintro
    | (DCC 𝟚), .bool
    | (DCC 𝟙₂), .true
    | (DCC 𝟘₂), .false => ⟨_, by constructor⟩
    | DCC (f x), .app => by
      have hlt₁ : literal_size f < literal_size (DCC (f x)) := by
        have x_pos := literal_size_pos (e := x)
        match heq_x : literal_size x with
        | .zero | .succ _n => grind
      have hlt₂ : literal_size x < literal_size (DCC (f x)) := by
        have f_pos := literal_size_pos (e := f)
        match heq_f : literal_size f with
        | .zero | .succ _n => grind
      have hn : IsEtaRedex (DCC (f x)) → False := fun h => by cases h
      exact ⟨_, .congr hn (devel_eta _).2 (devel_eta _).2⟩
  | .inr (.inl ⟨heq⟩) => by
    vars_decreasing [0] in e
    match heq_red : e, View.view' (r := IsEtaRedex) e with
    | (DCC (Id A)), .inl .id =>
      subst heq_red
      exact ⟨_, .id (devel_eta _).2⟩
    | (DCC (`B x)), .inl .quot => simp [heq_red, point_arity] at heq
    | e, .inr hn =>
      subst heq_red
      exact ⟨_, .point₁ hn.1 heq (devel_eta _).2⟩
  | .inr (.inr (.inl ⟨heq⟩)) => by
    vars_decreasing [0, 1] in e
    match heq_red : e, View.view' (r := IsEtaRedex) e with
    | (DCC (Id A)), .inl .id =>
      simp [heq_red, point_arity] at heq
    | (DCC (`B x)), .inl .quot =>
      subst heq_red
      exact ⟨_, .quot (devel_eta _).2 (devel_eta _).2⟩
    | e, .inr hn =>
      subst heq_red
      exact ⟨_, .point₂ hn.1 heq (devel_eta _).2 (devel_eta _).2⟩
  | .inr (.inr (.inr (.inl ⟨heq⟩))) => by
    match heq_red : e, View.view' (r := ViewCurrReduct) e with
    | _, .inl (.quot (B' := B) (x' := x)) =>
      vars_decreasing [B, x] in e with [heq_red]
      exact ⟨_, .curr_quot_cong (devel_eta _).2 (devel_eta _).2⟩
    | _, .inl (.id (A' := A)) =>
      vars_decreasing [A] in e with [heq_red]
      subst heq_red
      exact ⟨_, .curr_id_cong (devel_eta _).2⟩
    | e, .inr hn₁ =>
      match heq_red₂ : e, View.view' (r := ViewMkc) e with
      | _, .inl (.mk (B := B) (x := x) (y := y)) =>
        vars_decreasing [B, x, y] in e with [heq_red, heq_red₂]
        exact ⟨_, .mkc_cong (devel_eta _).2 (devel_eta _).2 (devel_eta _).2⟩
      | _, .inr hn₂ =>
        subst heq_red; subst heq_red₂
        exact ⟨_, .refl_point₃ hn₂.1 hn₁.1 heq⟩
  | .inr (.inr (.inr (.inr ⟨heq⟩))) => by
    cases e
    <;> cases_arity
termination_by literal_size e

scoped syntax "(*η" gen_dcc ")" : gen_dcc

open Dsl in
macro_rules
  | `(term| *η $A:gen_dcc) => `(((devel_eta (DCC $A)).1))
  | `(term| DCC[$ty] (*η $A:gen_dcc)) => `(DCC[$ty] #(*η $A))

theorem DevelEta.complete (h : *η A B) : devel_eta A =  ⟨B, h⟩ := by
  induction h
  case congr =>
    expose_names
    unfold devel_eta
    simp [cases_point_arity', point_arity, has_no_points, a_ih, a_ih_1]
  case point₁ =>
    expose_names
    unfold devel_eta
    have heq : cases_point_arity' e = (.inr (.inl ⟨heq⟩)) := cases_point_eq₁ heq
    rw [heq]
    simp
    have heq₂ := View.complete'' _ ⟨h⟩
    grind
  case point₂ =>
    expose_names
    unfold devel_eta
    have heq : cases_point_arity' e = (.inr (.inr (.inl ⟨heq⟩))) := cases_point_eq₂ heq
    rw [heq]
    simp
    have heq₂ := View.complete'' _ ⟨h⟩
    grind
  case quot | id =>
    expose_names
    unfold devel_eta
    simp [cases_point_arity', point_arity, View.view', View.view, is_eta_redex]
    simp_all
  case curr_quot_cong | curr_id_cong =>
    expose_names
    unfold devel_eta
    try (
      have h : View.view' (r := ViewCurrReduct)
                          (top.curr (top.quot B_1) ((top.sigma (top.quot B_1)).quot x)) = .inl .quot
          := View.complete' _ ViewCurrReduct.quot)
    try (
      have h : View.view' (r := ViewCurrReduct)
                          (top.curr (top.quot A_1) (top.quot A_1).sndc) = .inl .id
          := View.complete' _ ViewCurrReduct.id)
    simp [cases_point_arity', point_arity, h]
    simp_all
  case mkc_cong =>
    expose_names
    unfold devel_eta
    have hn : View.view' (r := ViewCurrReduct) (B_1.mkc x y) = .inr ⟨fun h => nomatch h⟩
       := View.complete'' (e := B_1.mkc x y) ViewCurrReduct ⟨fun h => nomatch h⟩
    have hh : View.view' (r := ViewMkc) (B_1.mkc x y) = .inl .mk := View.complete' (e := B_1.mkc x y) _ ViewMkc.mk
    have heq_ar : cases_point_arity' (B_1.mkc x  y) = .inr (.inr (.inr (.inl ⟨rfl⟩))) := by simp [cases_point_arity', point_arity]
    simp [heq_ar, point_arity, hn, hh]
    simp_all
  case refl_point₃ =>
    expose_names
    unfold devel_eta
    have hn := View.complete'' _ ⟨hn₁⟩
    have hh := View.complete'' _ ⟨hn₂⟩
    have heq_ar : cases_point_arity' e = .inr (.inr (.inr (.inl ⟨by simp_all⟩))) := cases_point_eq₃ (by assumption)
    simp [heq_ar, point_arity, hn, hh]
  any_goals (
    unfold devel_eta
    simp [cases_point_arity', point_arity, has_no_points])

theorem ParRedEta.diamond
  (hr₁ : A ⇒η B)
  (hr₂ : A ⇒η C)
  : B ⇒η (*η A) ∧ C ⇒η (*η A) :=
  ⟨hr₁.triangle (devel_eta _).2, hr₂.triangle (devel_eta _).2⟩

theorem RedEta.diamond
  (hr₁ : A →η B)
  (hr₂ : A →η C)
  : ∃ D, B ↠η D ∧ C ↠η D :=
  have ⟨h₁, h₂⟩ := hr₁.to_par_red.diamond hr₂.to_par_red
  ⟨_, h₁.to_red_star, h₂.to_red_star⟩

theorem ParRedEta.strip
  (hr₁ : A ⇒η B)
  (hr₂ : A ⇒η* C) : ∃ D, B ⇒η* D ∧ C ⇒η D := by
  induction hr₂ using Relation.ReflTransGen.head_induction_on generalizing B with
  | refl => exact ⟨_, .refl, hr₁⟩
  | head hr hrt a_ih =>
    have ⟨h₁, h₂⟩ := hr.diamond hr₁
    have ⟨D, h₃, h₄⟩ := a_ih h₁
    exact ⟨_, .trans (.single h₂) h₃, h₄⟩

end Expr

namespace Relation

namespace ReflTransGen

open Expr

theorem par_red_eta_conf
  (hrt₁ : A ⇒η* B)
  (hrt₂ : A ⇒η* C)
  : ∃ D, B ⇒η* D ∧ C ⇒η* D := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on generalizing C with
  | refl => exact ⟨_, hrt₂, .refl⟩
  | head hr₁ hrt₃ a_ih =>
    have ⟨D, h₁, h₂⟩ := hr₁.strip hrt₂
    have ⟨D, h₃, h₄⟩ := a_ih h₁
    have ⟨D, h₅, h₆⟩ := a_ih (hrt₃.trans h₃)
    exact ⟨_, h₃, .trans (.single h₂) h₄⟩

theorem red_eta_conf
  (hr₁ : A ↠η B)
  (hr₂ : A ↠η C)
  : ∃ D, B ↠η D ∧ C ↠η D := by
  have hr₁' := hr₁.to_par_red_eta
  have hr₂' := hr₂.to_par_red_eta
  have ⟨D, h₁, h₂⟩ := hr₁'.par_red_eta_conf hr₂'
  exact ⟨_, h₁.to_red_eta, h₂.to_red_eta⟩

end ReflTransGen

end Relation
