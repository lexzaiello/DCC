import Dcc.Ast
import Dcc.Ast.View
import Dcc.Ast.Points
import Dcc.Relation
import Mathlib.Tactic.IntervalCases

/-
η rules:

(Λ A B (Eval A₂ B₂ x)) = x
(Eval A B (Λ A₂ B₂ x)) = x
(Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆)))))) = x
(⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄)))) = (Id A)
(⟨,⟩C (∘ (Fst B) x) (Λ A B₂ (∘ x (∘ (Snd B₃) (Fst B₄))))) = x
(∘ (∘ x y) z) = (∘ x (∘ y z))
-/

namespace Expr

open Dsl in
inductive IsRedex : Expr → Type
  | ind_w           : IsRedex (DCC ((W.Rec B C motive) x e ((W.Sup B₂ C₂) x₂ y f)))
  | ind_eq          : IsRedex (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃)))
  | pair            : IsRedex (DCC? ((⟨,⟩β M N) x))
  | eql             : IsRedex (DCC ((Eql B) x y))
  | eq_mk           : IsRedex (DCC ((=' B) x y z))
  | evalc           : IsRedex (DCC? ((Eval _α _β x) (,__β y z)))
  | ind_bool_true   : IsRedex (DCC? ((𝟚.Rec motive x y) env 𝟙₂))
  | ind_bool_false  : IsRedex (DCC? ((𝟚.Rec motive x y) env 𝟘₂))
  | quot            : IsRedex (DCC? ((`β x) y))
  | id              : IsRedex (DCC? ((Id α) x))
  | fstc            : IsRedex (DCC? ((Fst _β) (,β a b)))
  | sndc            : IsRedex (DCC? ((Snd _β) (,β a b)))
  | comp            : IsRedex (DCC? ((∘ x y) z))
  | curr            : IsRedex (DCC? ((Λ α β x) y z))
  | sigma           : IsRedex (DCC? ((Σ' B C) x))
  -- η rules
  | curr_eval       : IsRedex (DCC (Λ A B (Eval A₂ B₂ x)))
  | eval_curr       : IsRedex (DCC (Eval A B (Λ A₂ B₂ x)))
  | comp_assoc      : IsRedex (DCC (∘ (∘ x y) z))
  | eval_pair       : IsRedex (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆)))))))
  | id_pair         : IsRedex (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄)))))

@[dcc_rel]
def is_redex (e : Expr) : Option (IsRedex e) :=
  open Dsl in match e with
  | (DCC ((Eql B) x y))
  | (DCC ((=' B) x y z))
  | (DCC? ((⟨,⟩β M N) x))
  | (DCC? ((Eval _α _β x) (,__β y z)))
  | (DCC? ((`β x) y))
  | (DCC? ((Id α) x))
  | (DCC? ((Fst _β) (,β a b)))
  | (DCC? ((Snd _β) (,β a b)))
  | (DCC? ((∘ x y) z))
  | (DCC? ((Λ α β x) y z))
  | (DCC? ((𝟚.Rec motive x y) env 𝟙₂))
  | (DCC? ((𝟚.Rec motive x y) env 𝟘₂))
  | (DCC? ((Σ' B C) x))
  | (DCC ((W.Rec B C motive) x e ((W.Sup B₂ C₂) x₂ y f)))
  | (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃)))
  | (DCC (Λ A B (Eval A₂ B₂ x)))
  | (DCC (Eval A B (Λ A₂ B₂ x)))
  | (DCC (∘ (∘ x y) z))
  | (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆)))))))
  | (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) =>
    .some (by constructor)
  | _ => .none

instance : View IsRedex where
  view := is_redex

open Dsl in
inductive Red        : Expr → Expr → Prop
  | ind_w            : Red (DCC ((W.Rec B C motive) x e ((W.Sup B₂ C₂) x₂ y f))) (DCC (e y f (∘ ((W.Rec B C motive) x₂ e) f)))
  | ind_eq           : Red (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃))) (DCC (case_refl env x ((Refl B₂) env₂ x₃)))
  | pair             : Red (DCC? ((⟨,⟩β M N) x)) (DCC? (,(β x) (M x) (N x (M x))))
  | eql              : Red (DCC ((Eql B) x y)) (DCC (= (B x) y y))
  | eq_mk            : Red (DCC ((=' B) x y z)) (DCC (= (B x) y z))
  | evalc            : Red (DCC? ((Eval _α _β x) (,__β y z))) (DCC (x y z))
  | ind_bool_true    : Red (DCC? ((𝟚.Rec motive x y) env 𝟙₂)) (DCC (x env 𝟙₂))
  | ind_bool_false   : Red (DCC? ((𝟚.Rec motive x y) env 𝟘₂)) (DCC (y env 𝟘₂))
  | quot             : Red (DCC? ((`β x) y)) x
  | id               : Red (DCC? ((Id α) x)) x
  | fstc             : Red (DCC? ((Fst _β) (,β a b))) a
  | sndc             : Red (DCC? ((Snd _β) (,β a b))) b
  | comp             : Red (DCC? ((∘ x y) z)) (DCC (x (y z)))
  | curr             : Red (DCC? ((Λ α β x) y z)) (DCC? (x (,β y z)))
  | sigma            : Red (DCC? ((Σ' B C) x)) (DCC (Σ (B x) (C x)))
  -- η rules
  | curr_eval        : Red (DCC (Λ A B (Eval A₂ B₂ x))) x
  | eval_curr        : Red (DCC (Eval A B (Λ A₂ B₂ x))) x
  | comp_assoc       : Red (DCC (∘ (∘ x y) z)) (DCC (∘ x (∘ y z)))
  | eval_pair        : Red (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆))))))) x
  | id_pair          : Red (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) (DCC (Id A))
  | point            : (n : ℕ)
    → (h   : n < point_arity e)
    → Red ((points e).get ⟨n, h⟩) p'
    → Red e (e.set_points ((points e).set n p'))
  | congr_fun        : Red f f' → Red (DCC (f x)) (DCC (f' x))
  | congr_arg        : Red x x' → Red (DCC (f x)) (DCC (f x'))

open Dsl in
inductive ParRed    : Expr → Expr → Prop
  | refl_hole       : ParRed (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : ParRed (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : ParRed (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : ParRed (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : ParRed (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : ParRed (DCC ∗) (DCC ∗)
  | refl_bool       : ParRed (DCC 𝟚) (DCC 𝟚)
  | refl_true       : ParRed (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : ParRed (DCC 𝟘₂) (DCC 𝟘₂)
  | ind_w           : ParRed e e'
    → ParRed y y'
    → ParRed f f'
    → ParRed x₂ x'
    → ParRed (DCC (W.Rec B C motive)) w_rec'
    → ParRed (DCC ((W.Rec B C motive) x e ((W.Sup B₂ C₂) x₂ y f))) (DCC (e' y' f' (∘ (w_rec' x' e') f')))
  | ind_eq           : ParRed case_refl case_refl'
    → ParRed env env'
    → ParRed x x'
    → ParRed (DCC ((Refl B₂) env₂ x₃)) x₂'
    → ParRed (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃))) (DCC (case_refl' env' x' x₂'))
  | pair            : ParRed (DCC (β x)) β'
    → ParRed (DCC (M x)) M'
    → ParRed (DCC (N x)) N'
    → ParRed (DCC? ((⟨,⟩β M N) x)) (DCC? (,β' M' (N' M')))
  | eql             : ParRed (DCC (B x)) B'
    → ParRed y y'
    → ParRed (DCC ((Eql B) x y)) (DCC (= B' y' y'))
  | eq_mk           : ParRed (DCC (B x)) B'
    → ParRed y y'
    → ParRed z z'
    → ParRed (DCC ((=' B) x y z)) (DCC (= B' y' z'))
  | evalc           : ParRed (DCC (x y)) x'
    → ParRed z z'
    → ParRed (DCC? ((Eval _α _β x) (,__β y z))) (DCC (x' z'))
  | quot            : ParRed x x' → ParRed (DCC? ((`β x) y)) x'
  | id              : ParRed x x' → ParRed (DCC? ((Id α) x)) x'
  | fstc            : ParRed a a' → ParRed (DCC? ((Fst _β) (,β a b))) a'
  | sndc            : ParRed b b' → ParRed (DCC? ((Snd _β) (,β a b))) b'
  | comp            : ParRed x x' → ParRed (DCC (y z)) y' → ParRed (DCC? ((∘ x y) z)) (DCC (x' y'))
  | curr            : ParRed x x' → ParRed (DCC (,β y z)) y' → ParRed (DCC? ((Λ α β x) y z)) (DCC? (x' y'))
  | sigma           : ParRed (DCC (B x)) B' → ParRed (DCC (C x)) C' → ParRed (DCC? ((Σ' B C) x)) (DCC (Σ B' C'))
  | ind_bool_true   : ParRed (DCC (x env)) f' → ParRed (DCC? ((𝟚.Rec motive x y) env 𝟙₂)) (DCC (f' 𝟙₂))
  | ind_bool_false  : ParRed (DCC (y env)) f' → ParRed (DCC? ((𝟚.Rec motive x y) env 𝟘₂)) (DCC (f' 𝟘₂))
  | curr_eval       : ParRed x x' → ParRed (DCC (Λ A B (Eval A₂ B₂ x))) x'
  | eval_curr       : ParRed x x' → ParRed (DCC (Eval A B (Λ A₂ B₂ x))) x'
  | comp_assoc      : ParRed x x' → ParRed (DCC (∘ y z)) y' → ParRed (DCC (∘ (∘ x y) z)) (DCC (∘ x' y'))
  | eval_pair       : ParRed x x' → ParRed (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆))))))) x'
  | id_pair         : ParRed A A' → ParRed (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) (DCC (Id A'))
  | congr           : ParRed f f' → ParRed x x' → ParRed (DCC (f x)) (DCC (f' x'))
  | point₁          : (heq : point_arity e = 1) → ParRed e.points[0] x' → ParRed e (e.set_points ⟨#[x'], by simp_all⟩)
  | point₂          : (heq : point_arity e = 2) → ParRed e.points[0] x' → ParRed e.points[1] y' → ParRed e (e.set_points ⟨#[x', y'], by simp_all⟩)
  | point₃          : (heq : point_arity e = 3) → ParRed e.points[0] x' → ParRed e.points[1] y' → ParRed e.points[2] z' → ParRed e (e.set_points ⟨#[x', y', z'], by simp_all⟩)

scoped syntax gen_dcc "→ᵦ" gen_dcc  : term
scoped syntax gen_dcc "↠ᵦ" gen_dcc  : term
scoped syntax gen_dcc "⇒ᵦ" gen_dcc  : term
scoped syntax gen_dcc "⇒ᵦ*" gen_dcc : term
scoped syntax "*ᵦ" gen_dcc+         : term

open Dsl in
macro_rules
  | `($A:gen_dcc →ᵦ $B:gen_dcc) => `(Red (DCC $A) (DCC $B))
  | `($A:gen_dcc ⇒ᵦ $B:gen_dcc) => `(ParRed (DCC $A) (DCC $B))
  | `($A:gen_dcc ↠ᵦ $B:gen_dcc) => `(Relation.ReflTransGen Red (DCC $A) (DCC $B))
  | `($A:gen_dcc ⇒ᵦ* $B:gen_dcc) => `(Relation.ReflTransGen ParRed (DCC $A) (DCC $B))

end Expr

namespace Relation

namespace ReflTransGen

open Expr

theorem congr_fun (hr : f ↠ᵦ f') : (f x) ↠ᵦ (f' x) := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_fun hr))

theorem congr_arg (hr : x ↠ᵦ x') : (f x) ↠ᵦ (f x') := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congr_arg hr))

theorem point' (hr : Relation.ReflTransGen Red ((points e).get ⟨n, h⟩) p') : Relation.ReflTransGen Red e (e.set_points ((points e).set n p')) := by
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
    have hr' := Red.point n (by grind) (heq_b ▸ hr)
    simp [heq] at hr'
    exact .single hr'

set_option maxHeartbeats 100000000000 in
theorem mk_point'
  {x y e : Expr}
  (hr : x ↠ᵦ y)
  (hn : n < point_arity e := by point_arity)
  (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl))
  : e ↠ᵦ #((e.set_points ((points e).set n y))) := by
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

namespace Expr

theorem ParRed.refl : A ⇒ᵦ A := by
  induction A
  <;> (
    constructor
    try (any_goals (assumption))
    try rfl)

/-
A →ᵦ B impiles A ⇒ᵦ B
-/
theorem Red.to_par_red (h : A →ᵦ B) : A ⇒ᵦ B := by
  induction h
  case congr_fun a_ih =>
    exact ParRed.congr a_ih .refl
  case congr_arg a_ih =>
    exact ParRed.congr .refl a_ih
  any_goals (
    constructor
    <;> exact .refl)
  case point e p' n hlt hr a_ih =>
    match e.cases_point_arity with
    | .inl heq => grind
    | .inr (.inl heq) =>
      match n with
      | 0 =>
        have hr' := ParRed.point₁ heq a_ih
        have heq : (e.set_points (e.points.set 0 p' hlt)) = (e.set_points ⟨#[p'], by simp [heq]⟩) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | .succ n => grind
    | .inr (.inr (.inl heq)) =>
      match n with
      | 0 =>
        have hr' := ParRed.point₂ heq a_ih .refl
        have heq : (e.set_points (e.points.set 0 p' hlt)) = (e.set_points ⟨#[p', e.points[1]], by simp [heq]⟩) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | 1 =>
        have hr' := ParRed.point₂ heq .refl a_ih
        have heq : (e.set_points (e.points.set 1 p' hlt)) = (e.set_points ⟨#[e.points[0], p'], by simp [heq]⟩) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | .succ (.succ n) => grind
    | .inr (.inr (.inr (.inl heq))) =>
      match n with
      | 0 =>
        have hr' := ParRed.point₃ heq a_ih .refl .refl
        have heq : (e.set_points ⟨#[p', e.points[1], e.points[2]], by simp [heq]⟩) = (e.set_points (e.points.set 0 p' hlt)) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | 1 =>
        have hr' := ParRed.point₃ heq .refl a_ih .refl
        have heq : (e.set_points ⟨#[e.points[0], p', e.points[2]], by simp [heq]⟩) = (e.set_points (e.points.set 1 p' hlt)) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | 2 =>
        have hr' := ParRed.point₃ heq .refl .refl a_ih
        have heq : (e.set_points ⟨#[e.points[0], e.points[1], p'], by simp [heq]⟩) = (e.set_points (e.points.set 2 p' hlt)) := by
          cases e
          <;> (simp [point_arity] at heq; try rfl)
        exact heq ▸ hr'
      | .succ (.succ (.succ n)) => grind
    | .inr (.inr (.inr (.inr heq))) =>
      cases e
      <;> (simp [point_arity] at heq)

theorem ParRed.to_red_star (h : A ⇒ᵦ B) : A ↠ᵦ B := by
  induction h
  any_goals (exact .refl)
  case congr ih₁ ih₂ =>
    exact .trans ih₁.congr_fun ih₂.congr_arg
  any_goals (
    focus
    try (
      apply Relation.ReflTransGen.trans
      · apply Relation.ReflTransGen.single
        constructor
      · assumption)
    done)
  case ind_bool_true ih  | ind_bool_false ih =>
    expose_names
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · exact ih.congr_fun
  case ind_eq =>
    expose_names
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact a_ih.congr_fun.congr_fun.congr_fun
      · apply Relation.ReflTransGen.trans
        · exact a_ih_1.congr_arg.congr_fun.congr_fun
        · apply Relation.ReflTransGen.trans
          · exact a_ih_2.congr_arg.congr_fun
          · exact a_ih_3.congr_arg
  case pair ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.mk_point' (n := 0)
      · apply Relation.ReflTransGen.trans
        · exact ih₂.mk_point' (n := 1)
        · apply Relation.ReflTransGen.trans
          · exact ih₃.congr_fun.mk_point' (n := 2)
          · exact ih₂.congr_arg.mk_point' (n := 2)
  case evalc ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.congr_fun
      · exact ih₂.congr_arg
  case comp ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.congr_fun
      · exact ih₂.congr_arg
  case eql ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.mk_point' (n := 0)
      · apply Relation.ReflTransGen.trans
        · exact ih₂.mk_point' (n := 1)
        · exact ih₂.mk_point' (n := 2)
  case eq_mk ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.mk_point' (n := 0)
      · apply Relation.ReflTransGen.trans
        · exact ih₂.mk_point' (n := 1)
        · exact ih₃.mk_point' (n := 2)
  case curr ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.congr_fun
      · exact ih₂.congr_arg
  case sigma ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact ih₁.mk_point' (n := 0)
      · exact ih₂.mk_point' (n := 1)
  case ind_w =>
    expose_names
    apply Relation.ReflTransGen.trans
    · apply Relation.ReflTransGen.single
      constructor
    · apply Relation.ReflTransGen.trans
      · exact a_ih.congr_fun.congr_fun.congr_fun
      · apply Relation.ReflTransGen.trans
        · exact a_ih_1.congr_arg.congr_fun.congr_fun
        · apply Relation.ReflTransGen.trans
          · exact a_ih_2.congr_arg.congr_fun
          · cases h_4
            any_goals (cases_arity)
            apply Relation.ReflTransGen.trans
            · exact (a_ih_4.congr_fun.congr_fun.mk_point' (n := 0)).congr_arg
            · apply Relation.ReflTransGen.trans
              · exact (a_ih_3.congr_arg.congr_fun.mk_point' (n := 0)).congr_arg
              · apply Relation.ReflTransGen.trans
                · dcc_simp
                  exact (a_ih.congr_arg.mk_point' (n := 0)).congr_arg
                · dcc_simp
                  expose_names
                  exact (a_ih_2.mk_point' (n := 1)).congr_arg
  case point₁ e p' heq hr ih₁ =>
    have h := ih₁.mk_point' (n := 0) (e := e)
    have heq : (e.set_points (e.points.set 0 p' (by simp [heq]))) = (e.set_points ⟨#[p'], by simp [heq]⟩) := by
      cases e
      <;> (simp [point_arity] at heq; try rfl)
    exact heq ▸ h
  case point₂ e x' y' heq hr₁ hr₂ ih₁ ih₂ =>
    apply Relation.ReflTransGen.trans
    · exact ih₁.mk_point' (n := 0)
    · cases e
      any_goals (simp [point_arity] at heq)
      any_goals (
        dcc_simp
        exact ih₂.mk_point' (n := 1))
  case point₃ e x' y' z' heq hr₁ hr₂ hr₃ ih₁ ih₂ ih₃ =>
    apply Relation.ReflTransGen.trans
    · exact ih₁.mk_point' (n := 0)
    · cases e
      any_goals (simp [point_arity] at heq)
      any_goals (
        dcc_simp
        apply Relation.ReflTransGen.trans
        · exact ih₂.mk_point' (n := 1)
        · dcc_simp
          exact ih₃.mk_point' (n := 2))

open Dsl in
inductive Devel : Expr → Expr → Prop
  | refl_hole       : Devel (DCC (hole _n)) (DCC (hole _n))
  | refl_subst      : Devel (DCC (Subst A x)) (DCC (Subst A x))
  | refl_sort       : Devel (DCC (Sort u)) (DCC (Sort u))
  | refl_top        : Devel (DCC 𝟙) (DCC 𝟙)
  | refl_bot        : Devel (DCC 𝟘) (DCC 𝟘)
  | refl_tintro     : Devel (DCC ∗) (DCC ∗)
  | refl_bool       : Devel (DCC 𝟚) (DCC 𝟚)
  | refl_true       : Devel (DCC 𝟙₂) (DCC 𝟙₂)
  | refl_false      : Devel (DCC 𝟘₂) (DCC 𝟘₂)
  | ind_w           : Devel e e'
    → Devel y y'
    → Devel f f'
    → Devel x₂ x'
    → Devel (DCC (W.Rec B C motive)) w_rec'
    → Devel (DCC ((W.Rec B C motive) x e ((W.Sup B₂ C₂) x₂ y f))) (DCC (e' y' f' (∘ (w_rec' x' e') f')))
  | ind_eq          : Devel case_refl case_refl'
    → Devel env env'
    → Devel x x'
    → Devel (DCC ((Refl B₂) env₂ x₃)) x₂'
    → Devel (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃))) (DCC (case_refl' env' x' x₂'))
  | pair            : Devel (DCC (β x)) β'
    → Devel (DCC (M x)) M'
    → Devel (DCC (N x)) N'
    → Devel (DCC? ((⟨,⟩β M N) x)) (DCC? (,β' M' (N' M')))
  | eql             : Devel (DCC (B x)) B'
    → Devel y y'
    → Devel (DCC ((Eql B) x y)) (DCC (= B' y' y'))
  | eq_mk           : Devel (DCC (B x)) B'
    → Devel y y'
    → Devel z z'
    → Devel (DCC ((=' B) x y z)) (DCC (= B' y' z'))
  | evalc           : Devel (DCC (x y)) x'
    → Devel z z'
    → Devel (DCC? ((Eval _α _β x) (,__β y z))) (DCC (x' z'))
  | ind_bool_true   : Devel (DCC (x env)) f' → Devel (DCC? ((𝟚.Rec motive x y) env 𝟙₂)) (DCC (f' 𝟙₂))
  | ind_bool_false  : Devel (DCC (y env)) f' → Devel (DCC? ((𝟚.Rec motive x y) env 𝟘₂)) (DCC (f' 𝟘₂))
  | quot            : Devel x x' → Devel (DCC? ((`β x) y)) x'
  | id              : Devel x x' → Devel (DCC? ((Id α) x)) x'
  | fstc            : Devel a a' → Devel (DCC? ((Fst _β) (,β a b))) a'
  | sndc            : Devel b b' → Devel (DCC? ((Snd _β) (,β a b))) b'
  | comp            : Devel (DCC (y z)) y' → Devel x x' → Devel (DCC? ((∘ x y) z)) (DCC (x' y'))
  | curr            : Devel x x' → Devel (DCC (,β y z)) y' → Devel (DCC? ((Λ α β x) y z)) (DCC? (x' y'))
  | sigma           : Devel (DCC (B x)) B' → Devel (DCC (C x)) C' → Devel (DCC? ((Σ' B C) x)) (DCC (Σ B' C'))
  -- η rules
  | curr_eval       : Devel x x' → Devel (DCC (Λ A B (Eval A₂ B₂ x))) x'
  | eval_curr       : Devel x x' → Devel (DCC (Eval A B (Λ A₂ B₂ x))) x'
  | comp_assoc      : Devel x x' → Devel (DCC (∘ y z)) y' → Devel (DCC (∘ (∘ x y) z)) (DCC (∘ x' y'))
  | eval_pair       : Devel x x' → Devel (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆))))))) x'
  | id_pair         : Devel A A' → Devel (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) (DCC (Id A'))
  -- Congruences
  | congr           : (IsRedex (DCC (f x)) → False) → Devel f f' → Devel x x' → Devel (DCC (f x)) (DCC (f' x'))
  | point₁          : (heq : point_arity e = 1) → Devel e.points[0] x' → Devel e (e.set_points ⟨#[x'], by simp_all⟩)
  | point₂          : (heq : point_arity e = 2) → Devel e.points[0] x' → Devel e.points[1] y' → Devel e (e.set_points ⟨#[x', y'], by simp_all⟩)
  | point₃          : (heq : point_arity e = 3) → Devel e.points[0] x' → Devel e.points[1] y' → Devel e.points[2] z' → Devel e (e.set_points ⟨#[x', y', z'], by simp_all⟩)

macro_rules
  | `(*ᵦ$A:gen_dcc $B:gen_dcc) => `(Devel (DCC $A) (DCC $B))

end Expr

namespace Relation

namespace ReflTransGen

open Expr

theorem to_par_red (h : A ↠ᵦ B) : A ⇒ᵦ* B := by
  induction h using head_induction_on with
  | refl =>
    exact .refl
  | head hr hrt a_ih =>
    have hr' := hr.to_par_red
    exact .trans (.single hr') a_ih

theorem to_red (h : A ⇒ᵦ* B) : A ↠ᵦ B := by
  induction h using head_induction_on with
  | refl =>
    exact .refl
  | head hr hrt a_ih =>
    have hr' := hr.to_red_star
    exact .trans hr' a_ih

end ReflTransGen

end Relation

