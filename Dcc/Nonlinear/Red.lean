import Dcc.Ast
import Dcc.Ast.Points
import Dcc.Attrs
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases

namespace Expr

namespace Nonlinear

open Dsl in
@[aesop safe (rule_sets := [DccForceStep]) [constructors], aesop unsafe 50% (rule_sets := [DccForceStep]) [cases]]
inductive Red : Expr → Expr → Prop
/-
Core reductions:
-/
  | eql            : Red (DCC ((Eql B) x y)) (DCC (= (B x) y y))
  | eq_mk          : Red (DCC ((=' B) x y z)) (DCC (= (B x) y z))
  | pair           : Red (DCC? ((⟨,⟩β M N) x)) (DCC? (,(β x) (M x) (N x (M x))))
  | evalc          : Red (DCC? ((Eval _α _β x) (,__β y z))) (DCC? (x y z))
  | quot           : Red (DCC? ((`β x) y)) x
  | id             : Red (DCC? ((Id α) x)) x
  | fstc           : Red (DCC? ((Fst _β) (,β a b))) a
  | sndc           : Red (DCC? ((Snd _β) (,β a b))) b
  | comp           : Red (DCC? ((∘ x y) z)) (DCC? (x (y z)))
  | curr           : Red (DCC? ((Λ α β x) y z)) (DCC? (x (,β y z)))
  | swap           : Red (DCC? ((Swap A B) (,B₂ x y))) (DCC? (,(`B A) y x))
  | ind_bool_true  : Red (DCC? ((𝟚.Rec motive x y) env 𝟙₂)) (DCC? (x env 𝟙₂))
  | ind_bool_false : Red (DCC? ((𝟚.Rec motive x y) env 𝟘₂)) (DCC? (y env 𝟘₂))
  | sigma          : Red (DCC? ((Σ' B C) x)) (DCC (Σ (B x) (C x)))
/-
Inner congruences:
-/
-- `(B, x)
  | point  : (n : ℕ) → (h : n < point_arity e) → Red ((points e).get ⟨n, h⟩) p' → Red e (e.set_points ((points e).set n p'))
  | point₂ : (n m : ℕ)
    → (h₁ : n < point_arity e)
    → (h₂ : (m + n.succ) < point_arity e)
    → Red ((points e).get ⟨n, h₁⟩) x'
    → Red ((points e).get ⟨m + n.succ, h₂⟩) y'
    → Red e (e.set_points (((points e).set n x').set (m + n.succ) y'))
  | point₃ : (n m o : ℕ)
    → (h₁ : n < point_arity e)
    → (h₂ : (m + n.succ) < point_arity e)
    → (h₃ : (o + (m + n.succ).succ) < point_arity e)
    → Red ((points e).get ⟨n, h₁⟩) x'
    → Red ((points e).get ⟨m + n.succ, h₂⟩) y'
    → Red ((points e).get ⟨(o + (m + n.succ).succ), h₃⟩) z'
    → Red e (e.set_points ((((points e).set n x').set (m + n.succ) y').set (o + (m + n.succ).succ) z'))
/-
App congruence:
-/
  | congrFun : Red f f' → Red (DCC? (f x)) (DCC? (f' x))
  | congrArg : Red x x' → Red (DCC? (f x)) (DCC? (f x'))
  | congr    : Red f f' → Red x x' → Red (DCC? (f x)) (DCC? (f' x'))

theorem Red.mkCongrFun (h : Red f f') : Red (DCC? (f x)) (DCC? (f' x)) := .congrFun h
theorem Red.mkCongArg (h : Red x x') : Red (DCC? (f x)) (DCC? (f x')) := .congrArg h

@[aesop safe forward (rule_sets := [DccForceReduce])]
theorem Red.elim_point₁ {A B : Expr} (hr : Red A B) (h_arr : point_arity A = 1 := by rfl) : ∃ p', B = (A.set_points (A.points.set 0 p')) ∧ Red A.points[0] p' := by
  unfold point_arity at h_arr
  split at h_arr
  any_goals (simp at h_arr)
  any_goals (
    expose_names
    dcc_simp
    cases hr
    simp at h_arr_1
    expose_names
    simp [point_arity] at h
    cases h
    dcc_simp
    assumption)
  any_goals (grind)

theorem Red.mk_point {x y e : Expr} (n : Fin (point_arity e) := by exact ⟨0, by grind⟩) (hr : Red x y := by assumption) (heq : (points e)[n] = x := by first | grind | (dcc_simp; rfl)) : Red e (e.set_points ((points e).set n y)) := .point n (by grind) (by
  cases heq
  exact hr)

theorem Red.instCongruent'_mp {e : Expr} {p : Fin (point_arity e)} (h : Red (points e)[p] p') : Red e (set_points e ((points e).set p p')) :=
  .point (↑ p) (by grind) h

theorem point_trans (_hr : Red ((points e).get ⟨n, h⟩) p') (hr' : Red p' w) : Red ((points ((e.set_points ((points e).set n p')))).get ⟨n, by
  have h := congr_point_arr (e := e) (p := ⟨n, h⟩) (p' := p')
  grind⟩) w := by
  have h := get_set_point (e := e) (p := ⟨n, h⟩) (p' := p')
  simp [h]
  assumption

theorem point_trans' (_hr : Red ((points e).get ⟨n, h⟩) p') (hr' : Relation.ReflTransGen Red p' w) : Relation.ReflTransGen Red ((points ((e.set_points ((points e).set n p')))).get ⟨n, by
  have h := congr_point_arr (e := e) (p := ⟨n, h⟩) (p' := p')
  grind⟩) w := by
  have h := get_set_point (e := e) (p := ⟨n, h⟩) (p' := p')
  simp [h]
  assumption

theorem point_trans'_refl (_hr : Red ((points e).get ⟨n, h⟩) p') (hr' : Relation.ReflGen Red p' w) : Relation.ReflGen Red ((points ((e.set_points ((points e).set n p')))).get ⟨n, by
  have h := congr_point_arr (e := e) (p := ⟨n, h⟩) (p' := p')
  grind⟩) w := by
  have h := get_set_point (e := e) (p := ⟨n, h⟩) (p' := p')
  simp [h]
  assumption

/-theorem mk_point₂ (hr₁ : Red x x') (hr₂ : Red y y') (heq : points e = ⟨#[x, y], h_ar⟩) : Relation.ReflTransGen Red e (e.set_points ⟨#[x', y'], by grind⟩) := by
  have h₁' := Red.point 0 (by grind) (e := e) (by
    simp [heq, Vector.get]
    exact hr₁)
  have h := congr_point_arr (e := e) (p := ⟨0, by grind⟩) (p' := x')
  have h₂' := Red.point 1 (by grind) (e := (e.set_points (e.points.set 0 x' (by grind)))) (by
    simp [points, set_points, Vector.get]
    exact hr₁)
  refine Relation.ReflTransGen.trans (.single h₁') (.single ?_)
  simp [heq]
  rw [set_points_eq_set_points₂]-/

@[aesop safe apply (rule_sets := [DccForceReduce])]
theorem refl_conf : ∃ B, Relation.ReflTransGen r A B ∧ Relation.ReflTransGen r A B := ⟨_, .refl, .refl⟩

@[aesop safe apply (rule_sets := [DccReduce])]
theorem congrFun_of_single (h : Red x x' := by assumption) : Relation.ReflTransGen Red (DCC? (x y)) (DCC? (x' y)) := .single (.congrFun h)

@[aesop safe apply (rule_sets := [DccReduce])]
theorem congrArg_of_single (h : Red y y' := by assumption) : Relation.ReflTransGen Red (DCC? (x y)) (DCC? (x y')) := .single (.congrArg h)

attribute [aesop safe (rule_sets := [DccForceReduce]) [constructors]] Relation.ReflTransGen

theorem congrFun' {f x f' : Expr} (hr : Relation.ReflTransGen Red f f') : Relation.ReflTransGen Red (DCC? (f x)) (DCC? (f' x)) := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congrFun hr))

theorem congrArg' {x x' : Expr} (hr : Relation.ReflTransGen Red x x') : Relation.ReflTransGen Red (DCC? (f x)) (DCC? (f x')) := by
  induction hr with
  | refl => exact .refl
  | tail hrt hr ih =>
    exact ih.trans (.single (.congrArg hr))

theorem congr' (hr₁ : Relation.ReflTransGen Red f f') (hr₂ : Relation.ReflTransGen Red x x') : Relation.ReflTransGen Red (DCC? (f x)) (DCC? (f' x')) := by
  induction hr₁ generalizing x x' with
  | refl =>
    induction hr₂ with
    | refl => exact .refl
    | tail hrt₂ hr₂ ih₂ =>
      exact ih₂.trans (.single (.congrArg hr₂))
  | tail hrt hr ih =>
    induction hr₂ generalizing f f' with
    | refl =>
      exact (ih .refl).trans (.single (.congrFun hr))
    | tail hrt₂ hr₂ ih₂ =>
      exact (ih hrt₂).trans (.single (.congr hr hr₂))

theorem congr'_refl (hr₁ : Relation.ReflGen Red f f') (hr₂ : Relation.ReflGen Red x x') : Relation.ReflGen Red (DCC? (f x)) (DCC? (f' x')) := by
  cases hr₁ with
  | refl =>
    cases hr₂ with
    | refl => exact .refl
    | single hr₂ =>
      exact .single (.congrArg hr₂)
  | single hr₁ =>
    cases hr₂ with
    | refl => exact .single (.congrFun hr₁)
    | single hr₂ => exact .single (.congr hr₁ hr₂)

theorem congrFun'_refl {f x f' : Expr} (hr : Relation.ReflGen Red f f') : Relation.ReflGen Red (DCC? (f x)) (DCC? (f' x)) := by
  induction hr with
  | refl => exact .refl
  | single hr =>
    exact (.single (.congrFun hr))

theorem congrArg'_refl {x x' : Expr} (hr : Relation.ReflGen Red x x') : Relation.ReflGen Red (DCC? (f x)) (DCC? (f x')) := by
  induction hr with
  | refl => exact .refl
  | single hr =>
    exact (.single (.congrArg hr))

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

theorem point'_refl (hr : Relation.ReflGen Red ((points e).get ⟨n, h⟩) p') : Relation.ReflGen Red e (e.set_points ((points e).set n p')) := by
  induction hr with
  | refl =>
    have heq := get_set_point (p := ⟨n, h⟩) (e := e) (p' := e.points.get ⟨n, h⟩)
    have heq' := get_set_point' (p := ⟨n, h⟩) (e := e) rfl
    simp [heq']
    exact .refl
  | single hr =>
    exact (.single (.point n (by grind) hr))

theorem point₂' (hr : Relation.ReflTransGen Red ((points e).get ⟨n, h⟩) p') : Relation.ReflTransGen Red e (e.set_points ((points e).set n p')) := by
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
theorem point₂'_refl (hr₁ : Relation.ReflGen Red ((points e).get ⟨n, hlt₁⟩) x') (hr₂ : Relation.ReflGen Red ((points e).get ⟨m + n.succ, hlt₂⟩) y') : Relation.ReflGen Red e (e.set_points (((points e).set n x').set (m + n.succ) y')) := by
  induction hr₁ with
  | refl =>
    induction hr₂ with
    | refl =>
      induction e
      any_goals (grind)
      any_goals (
        simp [set_points, points, Vector.get]
        exact .refl)
    | single hr =>
      induction e
      any_goals (grind)
      any_goals (
        simp [set_points, points, Vector.get]
        exact .single (.point (m + n.succ) (by grind) hr))
  | single hr =>
    induction hr₂ with
    | refl =>
      match cases_point_arity e with
      | .inl heq =>
        grind
      | .inr (.inl heq) =>
        simp [heq] at hlt₁
        simp [heq] at hlt₂
      | .inr (.inr (.inl heq)) =>
        simp [heq] at hlt₁
        simp [heq] at hlt₂
        interval_cases n
        · simp at hlt₂
          match m with
          | 0 =>
            cases e
            any_goals (grind)
            any_goals (
              simp [points, set_points, Vector.set, Vector.get]
              exact .single (.point _ hlt₁ hr))
          | 1 =>
            cases e <;> grind
        · simp at hlt₂
      | .inr (.inr (.inr (.inl heq))) =>
        simp [heq] at hlt₁
        simp [heq] at hlt₂
        interval_cases n
        · simp at hlt₂
          match m with
          | 1 | 0 =>
            cases e
            any_goals (grind only [point_arity])
            any_goals (
              simp [points, set_points, Vector.set, Vector.get]
              exact .single (.point _ hlt₁ hr))
        · simp at hlt₂
          match m with
          | 1 | 0 =>
            cases e
            any_goals (
              focus
              try (
                dsimp only [point_arity] at heq
                simp at heq)
              done)
            any_goals (
              simp [points, set_points, Vector.set, Vector.get]
              exact .single (.point _ (heq ▸ hlt₁) hr))
          | 2 => cases e <;> grind
        · simp at hlt₂
      | .inr (.inr (.inr (.inr heq))) =>
        simp [heq] at hlt₁
        simp [heq] at hlt₂
        cases e
        any_goals (
          focus
          try (
            dsimp only [point_arity] at heq
            simp at heq))
    | single hr₂ =>
      exact .single (.point₂ n m hlt₁ hlt₂ hr hr₂)

set_option maxHeartbeats 100000000000 in
theorem point₃'_refl
  (hr₁ : Relation.ReflGen Red ((points e).get ⟨n, hlt₁⟩) x')
  (hr₂ : Relation.ReflGen Red ((points e).get ⟨m + n.succ, hlt₂⟩) y')
  (hr₃ : Relation.ReflGen Red ((points e).get ⟨o + (m + n.succ).succ, hlt₃⟩) z') : Relation.ReflGen Red e (e.set_points ((((points e).set n x').set (m + n.succ) y').set (o + (m + n.succ).succ) z')) := by
  induction hr₁ with
  | refl =>
    induction hr₂ with
    | refl =>
      induction hr₃ with
      | refl =>
        cases e
        any_goals (grind)
        any_goals (
          simp [set_points, points, Vector.get]
          exact .refl)
      | single hr₃ =>
        match cases_point_arity e with
        | .inl heq =>
          grind
        | .inr (.inl heq) =>
          simp [heq] at hlt₁
          simp [heq] at hlt₂
        | .inr (.inr (.inl heq)) => grind
        | .inr (.inr (.inr (.inl heq))) =>
          rw [← set_points_eq_set_points₃_arr₃ heq]
          expose_names
          have heq : (e.set_points ⟨#[e.points.get ⟨n, hlt₁⟩, e.points.get ⟨m + n.succ, hlt₂⟩, b], by grind⟩) =
            e.set_points (e.points.set 2 b) := by
            cases e
            any_goals (
              focus
              try (
                dsimp only [point_arity] at heq
                simp at heq)
              done)
            any_goals (
              simp [set_points, points, Vector.get, Vector.set]
              grind)
          simp [heq]
          have heq_i : o + (m + n.succ).succ = 2 := by grind
          simp [← heq_i]
          · exact .single (.point _ hlt₃ hr₃)
          · grind
        | .inr (.inr (.inr (.inr heq))) =>
          match n with
          | 0 =>
            expose_names
            have heq₁ : (e.set_points
              ⟨#[e.points.get ⟨0, hlt₁⟩, e.points.get ⟨m + Nat.succ 0, hlt₂⟩, b, e.points[3]], by simp [heq]⟩) =
              (e.set_points (e.points.set 2 b)) := by
              cases e
              any_goals (grind)
            have heq₂ : (e.set_points
              ⟨#[e.points.get ⟨0, hlt₁⟩, e.points.get ⟨m + Nat.succ 0, hlt₂⟩, e.points[2], b], by simp [heq]⟩) =
              (e.set_points (e.points.set 3 b)) := by
              cases e
              any_goals (grind)
            have heq₃ : (e.set_points ⟨#[e.points.get ⟨0, hlt₁⟩, e.points[1], e.points.get ⟨1 + 1, by grind⟩, b], by simp [heq]⟩) =
              (e.set_points (e.points.set 3 b)) := by
              cases e
              any_goals (grind)
            simp_all
            match heq_m : m with
            | 0 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                rw [← set_points_eq_set_points₃_arr₄₁ heq]
                simp [heq₁]
                exact .single (.point _ hlt₃ hr₃)
              | 1 =>
                cases heq_o
                rw [← set_points_eq_set_points₃_arr₄₃ heq]
                simp [heq₂]
                exact .single (.point _ hlt₃ hr₃)
              | .succ (.succ i) => grind
            | 1 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                rw [← set_points_eq_set_points₃_arr₄₂₃ heq]
                simp [heq₃]
                exact .single (.point _ hlt₃ hr₃)
              | .succ i => grind
            | 2 =>
              cases heq_m
              match heq_o : o with
              | 0 | .succ i  => grind
            | .succ (.succ (.succ i)) => grind
          | 1 =>
            match heq_m : m with
            | 0 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                expose_names
                have heq₀ : (e.set_points (((e.points.set 1 (e.points.get ⟨1, hlt₁⟩) hlt₁).set (0 + Nat.succ 1) (e.points.get ⟨0 + Nat.succ 1, hlt₂⟩) hlt₂).set (0 + (0 + Nat.succ 1).succ) b hlt₃)) = e.set_points ⟨#[e.points[0], e.points[1], e.points[2], b], by simp [heq]⟩ := by
                  cases e <;> grind
                have heq₀₁ : e.set_points ⟨#[e.points[0], e.points[1], e.points[2], b], by simp [heq]⟩ = e.set_points (e.points.set 3 b) := by
                  cases e <;> grind
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₃ hr₃)
              | .succ i => grind
            | 1 => grind
            | .succ (.succ i) => grind
          | .succ (.succ n) => grind
    | single hr₂ =>
      induction hr₃ with
      | refl =>
        match cases_point_arity e with
        | .inl heq =>
          grind
        | .inr (.inl heq) =>
          simp [heq] at hlt₁
          simp [heq] at hlt₂
        | .inr (.inr (.inl heq)) =>
          simp [heq] at hlt₁
          simp [heq] at hlt₂
          interval_cases n
          · simp at hlt₂
            match m with
            | 0 | 1 => cases e <;> grind
          · simp at hlt₂
        | .inr (.inr (.inr (.inl heq))) =>
          match n with
          | 0 =>
            match m with
            | 0 =>
              match o with
              | 0 =>
                expose_names
                have heq₀ : (e.set_points (((e.points.set 0 (e.points.get ⟨0, hlt₁⟩) hlt₁).set (0 + Nat.succ 0) b hlt₂).set (0 + (0 + Nat.succ 0).succ) (e.points.get ⟨0 + (0 + Nat.succ 0).succ, hlt₃⟩) hlt₃)) =
                  (e.set_points ⟨#[e.points[0], b, e.points[2]], by simp [heq]⟩) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set, Vector.get])
                have heq₀₁ : (e.set_points ⟨#[e.points[0], b, e.points[2]], by simp [heq]⟩) = e.set_points (e.points.set 1 b) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set])
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₂ hr₂)
              | .succ i => grind
            | .succ i => grind
          | .succ i => grind
        | .inr (.inr (.inr (.inr heq))) =>
          match n with
          | 0 =>
            match heq_m : m with
            | 0 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                expose_names
                have heq₀ : (e.set_points (((e.points.set 0 (e.points.get ⟨0, hlt₁⟩) hlt₁).set (0 + Nat.succ 0) b hlt₂).set (0 + (0 + Nat.succ 0).succ) (e.points.get ⟨0 + (0 + Nat.succ 0).succ, hlt₃⟩) hlt₃)) = e.set_points ⟨#[e.points[0], b, e.points[2], e.points[3]], by simp [heq]⟩ := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set, Vector.get])
                have heq₀₁ : e.set_points ⟨#[e.points[0], b, e.points[2], e.points[3]], by simp [heq]⟩ = e.set_points (e.points.set 1 b) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set])
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₂ hr₂)
              | 1 =>
                cases heq_o
                expose_names
                have heq₀ : (e.set_points (((e.points.set 0 (e.points.get ⟨0, hlt₁⟩) hlt₁).set (0 + Nat.succ 0) b hlt₂).set (1 + (0 + Nat.succ 0).succ) (e.points.get ⟨1 + (0 + Nat.succ 0).succ, hlt₃⟩) hlt₃)) = e.set_points ⟨#[e.points[0], b, e.points[2], e.points[3]], by simp [heq]⟩ := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set, Vector.get])
                have heq₀₁ : e.set_points ⟨#[e.points[0], b, e.points[2], e.points[3]], by simp [heq]⟩ = e.set_points (e.points.set 1 b) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set])
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₂ hr₂)
              | .succ (.succ i) => grind
            | 1 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                expose_names
                have heq₀ : (e.set_points (((e.points.set 0 (e.points.get ⟨0, hlt₁⟩) hlt₁).set (1 + Nat.succ 0) b hlt₂).set (0 + (1 + Nat.succ 0).succ) (e.points.get ⟨0 + (1 + Nat.succ 0).succ, hlt₃⟩) hlt₃)) = e.set_points ⟨#[e.points[0], e.points[1], b, e.points[3]], by simp [heq]⟩ := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set, Vector.get])
                have heq₀₁ : e.set_points ⟨#[e.points[0], e.points[1], b, e.points[3]], by simp [heq]⟩ = e.set_points (e.points.set 2 b) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set])
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₂ hr₂)
              | .succ i => grind
            | 2 =>
              cases heq_m
              match heq_o : o with
              | 0 | .succ n => grind
            | .succ (.succ (.succ i)) => grind
          | 1 =>
            match heq_m : m with
            | 0 =>
              cases heq_m
              match heq_o : o with
              | 0 =>
                cases heq_o
                expose_names
                have heq₀ : (e.set_points (((e.points.set 1 (e.points.get ⟨1, hlt₁⟩) hlt₁).set (0 + Nat.succ 1) b hlt₂).set (0 + (0 + Nat.succ 1).succ) (e.points.get ⟨0 + (0 + Nat.succ 1).succ, hlt₃⟩) hlt₃)) = (e.set_points ⟨#[e.points[0], e.points[1], b, e.points[3]], by simp [heq]⟩) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set]; try grind)
                have heq₀₁ : (e.set_points ⟨#[e.points[0], e.points[1], b, e.points[3]], by simp [heq]⟩) = e.set_points (e.points.set 2 b) := by
                  cases e
                  any_goals (simp [set_points, points, Vector.set]; try grind)
                simp [heq₀, heq₀₁]
                exact .single (.point _ hlt₂ hr₂)
              | .succ i => grind
            | 1 =>
              match heq_o : o with
              | 0 | .succ n => grind
            | .succ (.succ i) => grind
          | .succ (.succ n) => grind
      | single hr₃ =>
        expose_names
        have heq₀ : (e.set_points (((e.points.set n (e.points.get ⟨n, hlt₁⟩) hlt₁).set (m + n.succ) b hlt₂).set (o + (m + n.succ).succ) b_1 hlt₃)) = e.set_points ((e.points.set (m + n.succ) b).set (o + (m + n.succ).succ) b_1) := by
          cases e
          any_goals (grind)
          any_goals (
            dcc_simp
            constructor
            · dcc_simp
              expose_names
              match heq_n : n with
              | 0 =>
                cases heq_n
                simp; try rfl
              | 1 => grind
            · dcc_simp; grind)
        simp [heq₀]
        have heq_m : o + (m + (n + 1)).succ = o + (m + n.succ).succ := by grind
        simp [← heq_m]
        simp [← heq_m] at hr₃
        exact .single (.point₂ (m + (n + 1)) o (by grind) (by grind) hr₂ hr₃)
  | single hr =>
    induction hr₂ with
    | refl =>
      induction hr₃ with
      | refl =>
        match cases_point_arity e with
        | .inl heq =>
          grind
        | .inr (.inl heq) =>
          simp [heq] at hlt₁
          simp [heq] at hlt₂
        | .inr (.inr (.inl heq)) =>
          grind
        | .inr (.inr (.inr (.inl heq))) =>
          have heq_n : n = 0 := by grind
          have heq_o : o = 0 := by grind
          have heq_m : m = 0 := by grind
          cases heq_n
          cases heq_o
          cases heq_m
          expose_names
          simp
          have heq₀ : (e.set_points (((e.points.set 0 b hlt₁).set 1 (e.points.get ⟨1, by grind⟩) (by grind)).set 2 (e.points.get ⟨2, by grind⟩) (by grind))) = e.set_points (e.points.set 0 b) := by
            cases e
            any_goals (grind)
            any_goals (
              dcc_simp
              constructor <;> rfl)
          simp [heq₀]
          exact .single (.point _ hlt₁ hr)
        | .inr (.inr (.inr (.inr heq))) =>
          match heq_n : n with
          | 0 =>
            cases heq_n
            expose_names
            have heq₀ : (e.set_points (((e.points.set 0 b hlt₁).set (m + Nat.succ 0) (e.points.get ⟨m + Nat.succ 0, hlt₂⟩) hlt₂).set (o + (m + Nat.succ 0).succ) (e.points.get ⟨o + (m + Nat.succ 0).succ, hlt₃⟩) hlt₃)) = e.set_points (e.points.set 0 b) := by
              cases e
              any_goals (grind)
            simp [heq₀]
            exact .single (.point _ hlt₁ hr)
          | 1 =>
            cases heq_n
            expose_names
            have heq₀ : (e.set_points (((e.points.set 1 b hlt₁).set (m + Nat.succ 1) (e.points.get ⟨m + Nat.succ 1, hlt₂⟩) hlt₂).set (o + (m + Nat.succ 1).succ) (e.points.get ⟨o + (m + Nat.succ 1).succ, hlt₃⟩) hlt₃)) = e.set_points (e.points.set 1 b) := by
              cases e <;> grind
            simp [heq₀]
            exact .single (.point _ hlt₁ hr)
          | .succ (.succ i) => grind
      | single hr₃ =>
        expose_names
        have heq₀ : (e.set_points (((e.points.set n b hlt₁).set (m + n.succ) (e.points.get ⟨m + n.succ, hlt₂⟩) hlt₂).set (o + (m + n.succ).succ) b_1 hlt₃)) = e.set_points ((e.points.set n b).set (o + (m + n.succ).succ) b_1) := by
          cases e
          any_goals (grind)
          any_goals (
            dcc_simp
            constructor
            · dcc_simp
              expose_names
              have heq : (([a, a_1, a_2].set n b).set (m + (n + 1)) (#v[a, a_1, a_2].get ⟨m + (n + 1), hlt₂⟩)) = ([a, a_1, a_2].set n b) := by
                match n with
                | 0 =>
                  match heq_m : m with
                  | 0 =>
                    cases heq_m
                    rfl
                | 1 =>
                  match heq_m : m with
                  | 0 =>
                    cases heq_m
                    rfl
              simp [heq]
            · dcc_simp; grind)
        simp [heq₀]
        have heq_m : o + m.succ + n.succ = o + (m + n.succ).succ := by grind
        simp [← heq_m]
        simp [← heq_m] at hr₃
        exact .single (.point₂ _ (o + m.succ) hlt₁ (by grind) hr hr₃)
    | single hr₂ =>
      induction hr₃ with
      | refl =>
        expose_names
        have heq₀ : (e.set_points (((e.points.set n b hlt₁).set (m + n.succ) b_1 hlt₂).set (o + (m + n.succ).succ) (e.points.get ⟨o + (m + n.succ).succ, hlt₃⟩) hlt₃)) = e.set_points ((e.points.set n b).set (m + n.succ) b_1) := by
          cases e
          any_goals (grind)
          any_goals (
            dcc_simp
            constructor
            · dcc_simp
              grind
            · dcc_simp
              expose_names
              match n with
              | 0 =>
                match heq_m : m with
                | 0 =>
                  cases heq_m
                  match heq_o : o with
                  | 0 =>
                    cases heq_o
                    simp
                    any_goals (rfl)
              | 1 =>
                match heq_m : m with
                | 0 =>
                  cases heq_m
                  match heq_o : o with
                  | 0 =>
                    cases heq_o
                    grind)
        simp [heq₀]
        exact .single (.point₂ _ _ hlt₁ hlt₂ hr hr₂)
      | single hr₃ =>
        exact .single (.point₃ n m o hlt₁ hlt₂ hlt₃ hr hr₂ hr₃)

set_option maxHeartbeats 100000000000 in
theorem mk_point' {x y e : Expr} (hr : Relation.ReflTransGen Red x y) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflTransGen Red e (e.set_points ((points e).set n y)) := by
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

theorem mk_point'' {x y e : Expr} (n : ℕ) (hr : Red x y := by assumption) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflTransGen Red e (e.set_points ((points e).set n y)) := mk_point' (.single hr)

set_option maxHeartbeats 100000000000 in
theorem mk_point'_refl {x y e : Expr} (hr : Relation.ReflGen Red x y) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflGen Red e (e.set_points ((points e).set n y)) := by
  match hr with
  | .refl =>
    unfold point_arity at hn
    split at hn
    any_goals (grind)
  | .single hr =>
    cases heq
    have hr' := point'_refl (.single hr)
    exact hr'

theorem mk_point''_refl {x y e : Expr} (n : ℕ) (hr : Red x y := by assumption) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflGen Red e (e.set_points ((points e).set n y)) := mk_point'_refl (.single hr)

set_option maxHeartbeats 100000000000 in
theorem mk_point₂_refl
  {x y e : Expr}
  (hr₁ : Relation.ReflGen Red x x')
  (hr₂ : Relation.ReflGen Red y y')
  (hlt₁ : n < point_arity e := by point_arity)
  (hlt₂ : m + n.succ < point_arity e := by point_arity)
  (heq₁ : (points e)[(Fin.mk n hlt₁)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (heq₂ : (points e)[(Fin.mk (m + n.succ) hlt₂)] = y := by first | rfl | grind | (dcc_simp; rfl)) :
    Relation.ReflGen Red e (e.set_points (((points e).set n x').set (m + n.succ) y')) := by
  have hr := point₂'_refl (heq₁ ▸ hr₁) (heq₂ ▸ hr₂)
  simp at hr
  exact hr

theorem mk_point₂'_refl
  {x y e : Expr}
  (n m : ℕ)
  (hr₁ : Red x x' := by assumption)
  (hr₂ : Red y y' := by assumption)
  (hlt₁ : n < point_arity e := by point_arity)
  (hlt₂ : (m + n.succ) < point_arity e := by point_arity)
  (heq₁ : (points e)[(Fin.mk n hlt₁)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (heq₂ : (points e)[(Fin.mk (m + n.succ) hlt₂)] = y := by first | rfl | grind | (dcc_simp; rfl)) :
    Relation.ReflGen Red e (e.set_points (((points e).set n x').set (m + n.succ) y')) := mk_point₂_refl (.single hr₁) (.single hr₂)

set_option maxHeartbeats 100000000000 in
theorem mk_point₃_refl
  {x y z e : Expr}
  (hr₁ : Relation.ReflGen Red x x')
  (hr₂ : Relation.ReflGen Red y y')
  (hr₃ : Relation.ReflGen Red z z')
  (hlt₁ : n < point_arity e := by point_arity)
  (hlt₂ : m + n.succ < point_arity e := by point_arity)
  (hlt₃ : o + (m + n.succ).succ < point_arity e := by point_arity)
  (heq₁ : (points e)[(Fin.mk n hlt₁)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (heq₂ : (points e)[(Fin.mk (m + n.succ) hlt₂)] = y := by first | rfl | grind | (dcc_simp; rfl))
  (heq₃ : (points e)[(Fin.mk (o + (m + n.succ).succ) hlt₃)] = z := by first | rfl | grind | (dcc_simp; rfl)):
    Relation.ReflGen Red e (e.set_points ((((points e).set n x').set (m + n.succ) y').set (o + (m + n.succ).succ) z')) := by
  have hr := point₃'_refl (heq₁ ▸ hr₁) (heq₂ ▸ hr₂) (heq₃ ▸ hr₃)
  simp at hr
  exact hr

theorem mk_point₃'_refl
  {x y z e : Expr}
  (n m o : ℕ)
  (hr₁ : Red x x' := by assumption)
  (hr₂ : Red y y' := by assumption)
  (hr₃ : Red z z' := by assumption)
  (hlt₁ : n < point_arity e := by point_arity)
  (hlt₂ : (m + n.succ) < point_arity e := by point_arity)
  (hlt₃ : (o + (m + n.succ).succ) < point_arity e := by point_arity)
  (heq₁ : (points e)[(Fin.mk n hlt₁)] = x := by first | rfl | grind | (dcc_simp; rfl))
  (heq₂ : (points e)[(Fin.mk (m + n.succ) hlt₂)] = y := by first | rfl | grind | (dcc_simp; rfl))
  (heq₃ : (points e)[(Fin.mk (o + (m + n.succ).succ) hlt₃)] = z := by first | rfl | grind | (dcc_simp; rfl)):
    Relation.ReflGen Red e (e.set_points ((((points e).set n x').set (m + n.succ) y').set (o + (m + n.succ).succ) z')) :=
  mk_point₃_refl (.single hr₁) (.single hr₂) (.single hr₃)

/-set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem Red.conf_point (h₁ : Red ((points e).get ⟨n, hn⟩) p') (h₂ : Red e C)
  (h : ∀ {C : Expr}, Red (e.points.get ⟨n, hn⟩) C → ∃ D, Relation.ReflTransGen Red p' D ∧ Relation.ReflTransGen Red C D) :
  ∃ D, Relation.ReflTransGen Red (e.set_points ((points e).set n p')) D ∧ Relation.ReflTransGen Red C D := by
  match cases_point_arity e with
  | .inl heq =>
    cases e
    any_goals (grind only [points, point_arity])
  | .inr (.inl heq) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          exact ⟨_, mk_point' h₁ (n := 0), mk_point' h₂ (n := 0)⟩)
  | .inr (.inr (.inl heq)) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
      | 1 =>
        match h₂ with
        | .point 1 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩)
  | .inr (.inr (.inr (.inl heq))) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
        | .point 2 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 2 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
      | 1 =>
        match h₂ with
        | .point 1 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
        | .point 2 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 2 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
      | 2 =>
        match h₂ with
        | .point 2 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point' h₁ (n := 2) (hn := ?_) (heq := ?_), mk_point' h₂ (n := 2) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩)
  | .inr (.inr (.inr (.inr heq))) =>
    cases e
    any_goals (grind only [points, point_arity])-/

abbrev Red.StrictDiamond (B C D : Expr) := Relation.ReflGen Red B D ∧ Relation.ReflGen Red C D

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem Red.conf_point_strict
  (h₁ : Red ((points e).get ⟨n, hn⟩) p')
  (h₂ : Red e C)
  (h : ∀ {C : Expr}, Red (e.points.get ⟨n, hn⟩) C → ∃ D, StrictDiamond p' C D) : ∃ D, StrictDiamond (e.set_points ((points e).set n p')) C D := by
  match cases_point_arity e with
  | .inl heq =>
    cases e
    any_goals (grind only [points, point_arity])
  | .inr (.inl heq) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          exact ⟨_, mk_point'_refl h₁ (n := 0), mk_point'_refl h₂ (n := 0)⟩)
  | .inr (.inr (.inl heq)) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point₂ 0 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₁
          exact ⟨_, mk_point₂_refl h₁ (.single hr₂) (n := 0) (m := 0), mk_point₂_refl h₂ .refl (n := 0) (m := 0)⟩
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point'_refl h₁ (n := 0) (hn := ?_) (heq := ?_), mk_point'_refl h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
      | 1 =>
        match h₂ with
        | .point₂ 0 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₂
          exact ⟨_, mk_point₂_refl (.single hr₁) h₁ (n := 0) (m := 0), mk_point₂_refl .refl h₂ (n := 0) (m := 0)⟩
        | .point 1 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point'_refl h₁ (n := 1) (hn := ?_) (heq := ?_), mk_point'_refl h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩)
  | .inr (.inr (.inr (.inl heq))) =>
    cases e
    any_goals (grind only [points, point_arity])
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point₃ 0 0 0 hlt₁ hlt₂ hlt₃ hr₁ hr₂ hr₃ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₁
          exact ⟨_, mk_point₃_refl h₁ (.single hr₂) (.single hr₃) (n := 0) (m := 0) (o := 0), mk_point₃_refl h₂ .refl .refl (n := 0) (m := 0) (o := 0)⟩
        | .point₂ 0 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₁
          exact ⟨_, mk_point₂_refl h₁ (.single hr₂) (n := 0) (m := 0), mk_point₂_refl h₂ .refl (n := 0) (m := 0)⟩
        | .point₂ 0 1 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₁
          exact ⟨_, mk_point₂_refl h₁ (.single hr₂) (n := 0) (m := 1), mk_point₂_refl h₂ .refl (n := 0) (m := 1)⟩
        | .point₂ 1 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          exact ⟨_, mk_point₃_refl .refl (.single hr₁) (.single hr₂) (n := 0) (m := 0) (o := 0),
            mk_point₃_refl (.single h₁) .refl .refl (n := 0) (m := 0) (o := 0)⟩
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point'_refl h₁ (n := 0) (hn := ?_) (heq := ?_), mk_point'_refl h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
        | .point 2 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 2 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
      | 1 =>
        match h₂ with
        | .point₃ 0 0 0 hlt₁ hlt₂ hlt₃ hr₁ hr₂ hr₃ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₂
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) h₁ (.single hr₃), mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl h₂ .refl⟩
        | .point₂ 0 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₂
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) h₁ .refl, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl h₂ .refl⟩
        | .point₂ 0 1 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) .refl (.single hr₂), mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl (.single h₁) .refl⟩
        | .point₂ 1 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₁
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl h₁ (.single hr₂), mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl h₂ .refl⟩
        | .point 1 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point'_refl h₁ (n := 1) (hn := ?_) (heq := ?_), mk_point'_refl h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
        | .point 2 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 2 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
      | 2 =>
        match h₂ with
        | .point₃ 0 0 0 hlt₁ hlt₂ hlt₃ hr₁ hr₂ hr₃ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₃
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) (.single hr₂) h₁, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl .refl h₂⟩
        | .point₂ 0 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) (.single hr₂) .refl, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl .refl (.single h₁)⟩
        | .point₂ 0 1 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₂
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) (.single hr₁) .refl h₁, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl .refl h₂⟩
        | .point₂ 1 0 hlt₁ hlt₂ hr₁ hr₂ =>
          simp [points, set_points, Vector.set]
          have ⟨_, h₁, h₂⟩ := h hr₂
          exact ⟨_, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl (.single hr₁) h₁, mk_point₃_refl (n := 0) (m := 0) (o := 0) .refl .refl h₂⟩
        | .point 2 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, mk_point'_refl h₁ (n := 2) (hn := ?_) (heq := ?_), mk_point'_refl h₂ (n := 2) (hn := ?_) (heq := ?_)⟩
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
          · simp [point_arity, set_points]
          · simp [set_points, points]; rfl
        | .point 0 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩
        | .point 1 hn hr =>
          simp [points, set_points]
          exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩)
  | .inr (.inr (.inr (.inr heq))) =>
    cases e
    any_goals (grind only [points, point_arity])

/-set_option maxHeartbeats 10000000000 in
@[dcc_reduce, aesop safe apply (rule_sets := [DccReduce])]
theorem Red.conf (h₁ : Red A B) (h₂ : Red A C) : ∃ D, Relation.ReflTransGen Red B D ∧ Relation.ReflTransGen Red C D := by
  induction h₁ generalizing C
  -- Inner congruences:
  case point h => exact conf_point (by assumption) h₂ h
  /-case unif_refl =>
    exact conf_unif_refl h₂-/
  /-case unif_bot_sort =>
    exact conf_unif_bot_sort h₂
  case unif_bot_prop =>
    exact conf_unif_bot_prop h₂-/
  case ind_bool_true =>
    match h₂ with
    | .ind_bool_true => exact ⟨_, .refl, .refl⟩
    | .congrFun (.congrFun (.point 0 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point 1 hn h)) =>
      exact ⟨_, .single (.congrFun (.congrFun h)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point 2 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.congrFun (.congrArg h)), .single (by constructor)⟩
    | .congrArg h => nomatch h
  case ind_bool_false =>
    match h₂ with
    | .ind_bool_false => exact ⟨_, .refl, .refl⟩
    | .congrFun (.congrFun (.point 0 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point 1 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point 2 hn h)) =>
      exact ⟨_, .single (.congrFun (.congrFun h)), .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.congrFun (.congrArg h)), .single (by constructor)⟩
    | .congrArg h => nomatch h
  case sigma =>
    match h₂ with
    | .sigma => exact ⟨_, .refl, .refl⟩
    | .congrFun (.point 0 hn h) => exact ⟨_, .single (.point 0 (by point_arity) (.congrFun h)), .single .sigma⟩
    | .congrFun (.point 1 hn h) => exact ⟨_, .single (.point 1 (by point_arity) (.congrFun h)), .single .sigma⟩
    | .congrArg h => exact ⟨_, .trans (.single (.point 0 (by point_arity) (.congrArg h))) (.single (.point 1 (by point_arity) (.congrArg h))), .single .sigma⟩
  case swap =>
    match h₂ with
    | .swap => exact ⟨_, .refl, .refl⟩
    | .congrFun (.point 1 hn h) => exact ⟨_, .single (.point 0 (by grind) (.point 0 (by simp [point_arity, points, Vector.get]) h)), .single .swap⟩
    | .congrFun (.point 0 hn h) => exact ⟨_, .single (.point 0 (by grind) (.point 1 (by simp [point_arity, points, Vector.get]) h)), .single .swap⟩
    | .congrArg h =>
      match h with
      | .point 0 hn h => exact ⟨_, .refl, .single .swap⟩
      | .point 1 hn h => exact ⟨_, .single (.point 2 (by grind) h), .single .swap⟩
      | .point 2 hn h => exact ⟨_, .single (.point 1 (by grind) h), .single .swap⟩
  -- Main reductions:
  case eql =>
    cases h₂ with
    | congrFun hr =>
      cases hr with
      | point =>
        expose_names
        simp [point_arity] at h
      | congrFun hr =>
        have ⟨_, h⟩ := hr.elim_point₁
        dcc_simp at h
        cases h.left
        exact ⟨_, .single (.point 0 (by grind) (.congrFun h.right)), .single (by constructor)⟩
      | congrArg hr =>
        exact ⟨_, .single (.point 0 (by grind) (.congrArg hr)), .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .trans (.single (.point 1 (by grind) hr)) (.single (.point 2 (by grind) hr)), .single (by constructor)⟩
    | _ => dcc_aesop' [force_reduce, force_step]
  case pair =>
    cases h₂ with
    | congrFun hr =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .single (hr.congrFun.mk_point (n := ⟨0, by grind⟩)), .single (by constructor)⟩
      | .point 1 hn hr =>
        exact ⟨_, .trans (.single (hr.congrFun.mk_point (n := ⟨1, by grind⟩))) (.single (hr.congrFun.congrArg.mk_point (n := ⟨2, by grind⟩))), .single (by constructor)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single (hr.congrFun.congrFun.mk_point (n := ⟨2, by grind⟩)), .single (by constructor)⟩
    | congrArg h =>
      exact ⟨_, .trans (.trans (.trans (.single (h.congrArg.mk_point (n := ⟨0, by grind⟩)))
        (.single (h.congrArg.mk_point (n := ⟨1, by grind⟩))))
        (.single (h.congrArg.congrArg.mk_point (n := ⟨2, by grind⟩))))
        (.single (h.congrArg.congrFun.mk_point (n := ⟨2, by grind⟩))), .single (by constructor)⟩
    | _ => dcc_aesop' [force_reduce, force_step]
  case evalc =>
    cases h₂ with
    | congrFun hr =>
      match hr with
      | .point 2 hn hr =>
        exact ⟨_, .single hr.congrFun.congrFun, .single .evalc⟩
      | .point 0 hn hr | .point 1 hn hr => exact ⟨_, .refl, .single .evalc⟩
    | congrArg hr =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .refl, .single .evalc⟩
      | .point 1 hn hr =>
        exact ⟨_, .single hr.congrArg.congrFun, .single .evalc⟩
      | .point 2 hn hr => exact ⟨_, .single hr.congrArg, .single .evalc⟩
    | _ => dcc_aesop' [force_reduce, force_step]
  case quot =>
    cases h₂ with
    | congrFun h =>
      match h with
      | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 1 hn hr => exact ⟨_, .single hr, .single (by constructor)⟩
    | congrArg h => exact ⟨_, .refl, .single (by constructor)⟩
    | _ => dcc_aesop' [force_reduce, force_step]
  case id =>
    cases h₂ with
    | congrFun hr =>
      have ⟨_, h⟩ := hr.elim_point₁
      cases h.left
      exact ⟨_, .refl, .single (by constructor)⟩
    | congrArg hr => exact ⟨_, .single hr, .single (by constructor)⟩
    | point =>
        expose_names
        simp [point_arity] at h
    | _ => exact ⟨_, .refl, .refl⟩
  case fstc | sndc =>
    cases h₂ with
    | congrFun hr =>
      have ⟨_, h⟩ := hr.elim_point₁
      cases h.left
      exact ⟨_, .refl, .single (by constructor)⟩
    | congrArg hr =>
      match hr with
      | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 2 hn hr | .point 1 hn hr => first | exact ⟨_, .single hr, .single (by constructor)⟩ | exact ⟨_, .refl, .single (by constructor)⟩
    | point =>
      expose_names
      simp [point_arity] at h
    | _ => exact ⟨_, .refl, .refl⟩
  case eq_mk =>
    match h₂ with
    | .congrFun (.congrFun (.congrFun (.point 0 hn h))) =>
      exact ⟨_, .single (.point 0 (by grind) (.congrFun h)), .single (by constructor)⟩
    | .congrFun (.congrFun (.congrArg h)) =>
      exact ⟨_, .single (.point 0 (by grind) (.congrArg h)), .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.point 1 (by grind) h), .single (by constructor)⟩
    | .congrArg h =>
      exact ⟨_, .single (.point 2 (by grind) h), .single (by constructor)⟩
    | .eq_mk => exact ⟨_, .refl, .refl⟩
  case comp =>
    cases h₂ with
    | congrFun hr =>
      match hr with
      | .point 0 hn hr => exact ⟨_, .single hr.congrFun, .single (by constructor)⟩
      | .point 1 hn hr => exact ⟨_, .single hr.congrFun.congrArg, .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .single hr.congrArg.congrArg, .single (by constructor)⟩
    | point =>
      expose_names
      simp [point_arity] at h
    | _ => exact ⟨_, .refl, .refl⟩
  case curr =>
    cases h₂ with
    | congrFun hr =>
      cases hr with
      | congrFun hr =>
        match hr with
        | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
        | .point 1 hn hr => exact ⟨_, .single (Red.point 0 (by grind) hr).congrArg, .single (by constructor)⟩
        | .point 2 hn hr => exact ⟨_, .single hr.congrFun, .single (by constructor)⟩
      | point =>
        expose_names
        simp [point_arity] at h
      | congrArg hr =>
        exact ⟨_, .single (.congrArg (Red.point 1 (by grind) hr)), .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .single (.congrArg (Red.point 2 (by grind) hr)), .single (by constructor)⟩
    | point =>
      expose_names
      simp [point_arity] at h
    | _ => exact ⟨_, .refl, .refl⟩
  case congrArg hr ih =>
    rename_i x x' f
    cases h₂
    case eq_mk =>
      exact ⟨_, .single (by constructor), .single (.point 2 (by grind) (by assumption))⟩
    case sigma =>
      exact ⟨_, .single .sigma, .trans (.single (.point 0 (by point_arity) (.congrArg hr))) (.single (.point 1 (by point_arity) (.congrArg hr)))⟩
    case ind_bool_true | ind_bool_false =>
      nomatch hr
    case point h => grind only [point_arity]
    /-case unif_bot_sort => nomatch hr
    case unif_bot_prop => nomatch hr-/
    case swap =>
      match hr with
      | .point 0 hn h =>
        exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn h =>
        exact ⟨_, .single (by constructor), .single (.point 2 (by grind) h)⟩
      | .point 2 hn h =>
        exact ⟨_, .single (by constructor), .single (.point 1 (by grind) h)⟩
    case eql =>
      exact ⟨_, .single (by constructor), .trans (.single (.point 1 (by grind) hr)) (.single (.point 2 (by grind) hr))⟩
    case pair =>
      exact ⟨_, .single (by constructor), .trans (.trans (mk_point'' 0 hr.congrArg) (mk_point'' 1 hr.congrArg))
        ((mk_point'' 2 hr.congrArg.congrArg).trans (mk_point'' 2 hr.congrArg.congrFun))⟩
    case evalc =>
      match hr with
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn hr => exact ⟨_, .single (by constructor), .single hr.congrArg.congrFun⟩
      | .point 2 hn hr => exact ⟨_, .single (by constructor), .single hr.congrArg⟩
    case quot => exact ⟨_, .single (by constructor), .refl⟩
    case id => exact ⟨_, .single (by constructor), .single (by assumption)⟩
    case sndc | fstc =>
      match hr with
      | .point 0 hn hr | .point 1 hn hr | .point 2 hn hr =>
        first
        | exact ⟨_, .single (by constructor), .refl⟩
        | exact ⟨_, .single (by constructor), .single (by assumption)⟩
    case comp =>
      exact ⟨_, .single (by constructor), .single hr.congrArg.congrArg⟩
    case curr => exact ⟨_, .single (by constructor), .single (.congrArg (.point 2 (by grind) (by assumption)))⟩
    case congrFun hr => exact ⟨_, .single (.congrFun hr), .single (.congrArg (by assumption))⟩
    case congrArg hr =>
      have ⟨_, h₁, h₂⟩ := ih hr
      exact ⟨_, congrArg' h₁, congrArg' h₂⟩
  case congrFun hr ih =>
    rename_i f f' x
    cases h₂
    <;> (try (
      have ⟨p', heq, hrp⟩ := hr.elim_point₁
      dcc_simp at heq; dcc_simp at hrp
      cases heq))
    case sigma =>
      match hr with
      | (.point 0 hn h) => exact ⟨_, .single .sigma, .single (.point 0 (by point_arity) (.congrFun h))⟩
      | (.point 1 hn h) => exact ⟨_, .single .sigma, .single (.point 1 (by point_arity) (.congrFun h))⟩
    case eq_mk =>
      match hr with
      | (.congrFun (.congrFun (.point 0 hn h))) =>
        exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.congrFun h))⟩
      | (.congrFun (.congrArg h)) =>
        exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.congrArg h))⟩
      | (.congrArg h) =>
        exact ⟨_, .single (by constructor), .single (.point 1 (by grind) h)⟩
    case point => grind only [point_arity]
    case ind_bool_true =>
      match hr with
      | .congrArg hr =>
        exact ⟨_, .single .ind_bool_true, .single (.congrFun (.congrArg hr))⟩
      | .congrFun (.point 0 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .refl⟩
      | .congrFun (.point 1 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .single (.congrFun (.congrFun hr))⟩
      | .congrFun (.point 2 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .refl⟩
    case ind_bool_false =>
      match hr with
      | .congrArg hr =>
        exact ⟨_, .single .ind_bool_false, .single (.congrFun (.congrArg hr))⟩
      | .congrFun (.point 0 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .refl⟩
      | .congrFun (.point 2 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .single (.congrFun (.congrFun hr))⟩
      | .congrFun (.point 1 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .refl⟩
    case swap =>
      match hr with
      | .point 0 hn h =>
        exact ⟨_, .single .swap, (.single (.point 0 (by grind) (.point 1 (by simp [points, point_arity, Vector.get]) h)))⟩
      | .point 1 hn h =>
        exact ⟨_, .single .swap, (.single (.point 0 (by grind) (.point 0 (by simp [points, point_arity, Vector.get]) h)))⟩
    case eql =>
      match hr with
      | .point n hn hr =>
        grind only [point_arity]
      | .congrFun (.point 0 hn hr) => exact ⟨_, .single .eql, .single (.point 0 (by grind) (.congrFun hr))⟩
      | .congrArg hr => exact ⟨_, .single .eql, .single (.point 0 (by grind) (.congrArg hr))⟩
    case pair =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .single (by constructor), mk_point'' 0 hr.congrFun⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (by constructor), .trans (mk_point'' 1 hr.congrFun) (mk_point'' 2 hr.congrFun.congrArg)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single (by constructor), mk_point'' 2 hr.congrFun.congrFun⟩
    case evalc =>
      match hr with
      | .point 2 hn hr =>
        exact ⟨_, .single (by constructor), .single hr.congrFun.congrFun⟩
      | .point 0 hn hr | .point 1 hn hr =>
        exact ⟨_, .single (by constructor), .refl⟩
    case quot =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (by constructor), .single (by assumption)⟩
    case id | fstc | sndc =>
      match hr with
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
    case comp =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .single (by constructor), .single hr.congrFun⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (by constructor), .single hr.congrFun.congrArg⟩
    case curr =>
      cases hr with
      | point _ hn _ => grind only [point_arity]
      | congrFun hr =>
        match hr with
        | .point 0 hn hr =>
          exact ⟨_, .single (by constructor), .refl⟩
        | .point 1 hn hr =>
          exact ⟨_, .single (by constructor), (congrArg' (mk_point'' 0))⟩
        | .point 2 hn hr =>
          exact ⟨_, .single (by constructor), .single (.congrFun (by assumption))⟩
      | congrArg hr => exact ⟨_, .single (by constructor), (congrArg' (mk_point'' 1))⟩
    case congrFun hr₂ =>
      have ⟨_, ha, hb⟩ := ih hr₂
      exact ⟨_, congrFun' ha, congrFun' hb⟩
    case congrArg hr => exact ⟨_, .single (.congrArg (by assumption)), .single (.congrFun (by assumption))⟩-/

set_option maxHeartbeats 10000000000 in
@[dcc_reduce, aesop safe apply (rule_sets := [DccReduce])]
theorem Red.conf_strict
  (h₁ : Red A B)
  (h₂ : Red A C) : ∃ D, StrictDiamond B C D := by
  induction h₁ generalizing C
  -- Inner congruences:
  case point h => exact conf_point_strict (by assumption) h₂ h
  case ind_bool_true =>
    match h₂ with
    | .congr hr₁ hr₂ => nomatch hr₂
    | .congrFun (.congr (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₂ hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 0 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 1 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr h hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 2 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₂ hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₁ hr₄)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
    | .ind_bool_true => exact ⟨_, .refl, .refl⟩
    | .congrFun (.congrFun (.point 0 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₁)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point 1 hn h)) =>
      exact ⟨_, .single (.congrFun (.congrFun h)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point 2 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.congrFun (.congrArg h)), .single (by constructor)⟩
    | .congrArg h => nomatch h
  case ind_bool_false =>
    match h₂ with
    | .congr hr₁ hr₂ => nomatch hr₂
    | .congrFun (.congr (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₃ hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 0 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 2 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr h hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point 1 hn h) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₂ hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congrArg hr₄)), .single (by constructor)⟩
    | .congrFun (.congr (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
      exact ⟨_, .single (.congrFun (.congr hr₂ hr₄)), .single (by constructor)⟩
    | .ind_bool_false => exact ⟨_, .refl, .refl⟩
    | .congrFun (.congrFun (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₃)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂)) =>
      dcc_simp
      exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
    | .congrFun (.congrFun (.point 0 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point 1 hn h)) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .congrFun (.congrFun (.point 2 hn h)) =>
      exact ⟨_, .single (.congrFun (.congrFun h)), .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.congrFun (.congrArg h)), .single (by constructor)⟩
    | .congrArg h => nomatch h
  case sigma =>
    match h₂ with
    | .congr (.point 0 hn h) hr₂ =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congr h hr₂) (.congrArg hr₂)), .single .sigma⟩
    | .congr (.point 1 hn h) hr₂ =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congrArg hr₂) (.congr h hr₂)), .single .sigma⟩
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hr₃ =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congr hr₁ hr₃) (.congr hr₂ hr₃)), .single .sigma⟩
    | .sigma => exact ⟨_, .refl, .refl⟩
    | .congrFun (.point 0 hn h) => exact ⟨_, .single (.point 0 (by point_arity) (.congrFun h)), .single .sigma⟩
    | .congrFun (.point 1 hn h) => exact ⟨_, .single (.point 1 (by point_arity) (.congrFun h)), .single .sigma⟩
    | .congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) =>
      exact ⟨_, .single (.point₂ 0 0 (by point_arity) (by point_arity) (.congrFun hr₁) (.congrFun hr₂)), .single .sigma⟩
    | .congrArg h => exact ⟨_, .single (.point₂ 0 0 (by point_arity) (by point_arity) (.congrArg h) (.congrArg h)), .single .sigma⟩
  case swap =>
    match h₂ with
    -- A, B     x
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point₂ 0 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) hr₄),
        .single (by constructor)⟩
    -- A, B     y
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point₂ 0 1 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) hr₄),
        .single (by constructor)⟩
    -- A, B     x y
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point₂ 1 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind)
                        (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) hr₄ hr₃),
        .single (by constructor)⟩
    -- A, B    _ x y
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point₃ 0 0 0 hn₃ hn₄ hn₅ hr₃ hr₄ hr₅) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind)
                        (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) hr₅ hr₄),
        .single (by constructor)⟩
    -- A, B
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point 0 hn h) =>
      exact ⟨_, .single (.point 0 (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁)),
        .single (by constructor)⟩
    -- A, B           x
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point 1 hn h) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) h),
        .single (by constructor)⟩
    -- A, B           y
    | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) (.point 2 hn h) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁) h),
        .single (by constructor)⟩
    --
    | .congr (.point 1 hn h) (.point₂ 0 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point 0 (by point_arity) h) hr₄)
        , .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point₂ 0 1 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point 0 (by point_arity) h) hr₄)
        , .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point₂ 1 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.point 0 (by point_arity) h) hr₄ hr₃)
        , .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point₃ 0 0 0 hn₃ hn₄ hn₅ hr₃ hr₄ hr₅) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.point 0 (by point_arity) h) hr₅ hr₄)
        , .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point 0 hn₂ hr₂) =>
      exact ⟨_, .single (.point 0 (by grind) (.point 0 (by point_arity) h)), .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point 1 hn₂ hr₂) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point 0 (by point_arity) h) hr₂)
        , .single (by constructor)⟩
    | .congr (.point 1 hn h) (.point 2 hn₂ hr₂) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point 0 (by point_arity) h) hr₂)
        , .single (by constructor)⟩
    --
    | .congr (.point 0 hn h) (.point₂ 0 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point 1 (by point_arity) h) hr₄)
        , .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point₂ 0 1 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point 1 (by point_arity) h) hr₄)
        , .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point₂ 1 0 hn₃ hn₄ hr₃ hr₄) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.point 1 (by point_arity) h) hr₄ hr₃)
        , .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point₃ 0 0 0 hn₃ hn₄ hn₅ hr₃ hr₄ hr₅) =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.point 1 (by point_arity) h) hr₅ hr₄)
        , .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point 0 hn₂ hr₂) =>
      exact ⟨_, .single (.point 0 (by grind) (.point 1 (by point_arity) h)), .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point 1 hn₂ hr₂) =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.point 1 (by point_arity) h) hr₂)
        , .single (by constructor)⟩
    | .congr (.point 0 hn h) (.point 2 hn₂ hr₂) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.point 1 (by point_arity) h) hr₂)
        , .single (by constructor)⟩
    --
    | .congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) =>
      exact ⟨_, .single (.point 0 (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁)), .single .swap⟩
    | .swap => exact ⟨_, .refl, .refl⟩
    | .congrFun (.point 1 hn h) => exact ⟨_, .single (.point 0 (by grind) (.point 0 (by simp [point_arity, points, Vector.get]) h)), .single .swap⟩
    | .congrFun (.point 0 hn h) => exact ⟨_, .single (.point 0 (by grind) (.point 1 (by simp [point_arity, points, Vector.get]) h)), .single .swap⟩
    | .congrArg h =>
      match h with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (.point 2 (by grind) hr₂), .single .swap⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (.point 1 (by grind) hr₂), .single .swap⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) hr₂ hr₁), .single .swap⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ => exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) hr₃ hr₂), .single .swap⟩
      | .point 0 hn h => exact ⟨_, .refl, .single .swap⟩
      | .point 1 hn h => exact ⟨_, .single (.point 2 (by grind) h), .single .swap⟩
      | .point 2 hn h => exact ⟨_, .single (.point 1 (by grind) h), .single .swap⟩
  -- Main reductions:
  case eql =>
    cases h₂ with
    | congr hr₁ hr₂ =>
      match hr₁ with
      | .point₃ _ _ _ _ _ _ _ _ _ | .point₂ _ _ _ _ _ _ => grind
      | .point _ _ _ =>
        expose_names
        simp [point_arity] at h
      | .congr hr₁ hr₂ =>
        have ⟨_, h⟩ := hr₁.elim_point₁
        dcc_simp at h
        cases h.left
        expose_names
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congr h.right hr₂) hr₂_1 hr₂_1),
          .single (by constructor)⟩
      | .congrFun hr =>
        have ⟨_, h⟩ := hr.elim_point₁
        dcc_simp at h
        cases h.left
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun h.right) hr₂ hr₂)
          , .single (by constructor)⟩
      | .congrArg hr =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg hr) hr₂ hr₂)
          , .single (by constructor)⟩
    | congrFun hr =>
      cases hr with
      | point₃ | point₂ =>
        grind
      | point =>
        expose_names
        simp [point_arity] at h
      | congr hr₁ hr₂ =>
        have ⟨_, h⟩ := hr₁.elim_point₁
        dcc_simp at h
        cases h.left
        exact ⟨_, .single (.point 0 (by grind) (.congr h.right hr₂)), .single (by constructor)⟩
      | congrFun hr =>
        have ⟨_, h⟩ := hr.elim_point₁
        dcc_simp at h
        cases h.left
        exact ⟨_, .single (.point 0 (by grind) (.congrFun h.right)), .single (by constructor)⟩
      | congrArg hr =>
        exact ⟨_, .single (.point 0 (by grind) (.congrArg hr)), .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) hr hr), .single (by constructor)⟩
    | eql => exact ⟨_, .refl, .refl⟩
    | point | point₂ | point₃ => grind
  case pair =>
    cases h₂ with
    | congr hr₁ hrx =>
      match hr₁ with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind)
                          (.congr hr₁ hrx) (.congr hr₂ hrx) (.congr (.congr hr₃ hrx) (.congr hr₂ hrx))),
          .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        dcc_simp
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congr hr₁ hrx) (.congr hr₂ hrx) (.congr (.congrArg hrx) (.congr hr₂ hrx))),
          .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        dcc_simp
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congr hr₁ hrx) (.congrArg hrx) (.congr (.congr hr₂ hrx) (.congrArg hrx))),
          .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        dcc_simp
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg hrx) (.congr hr₁ hrx) (.congr (.congr hr₂ hrx) (.congr hr₁ hrx))),
          .single (by constructor)⟩
      | .point 0 hn hr =>
        dcc_simp
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congr hr hrx) (.congrArg hrx) (.congr (.congrArg hrx) (.congrArg hrx))),
          .single (by constructor)⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg hrx) (.congr hr hrx) (.congr (.congrArg hrx) (.congr hr hrx)))
          , .single (by constructor)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg hrx) (.congrArg hrx) (.congr (.congr hr hrx) (.congrArg hrx)))
          , .single (by constructor)⟩
    | congrFun hr =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun hr₁) (.congrFun hr₂) (.congr (.congrFun hr₃) (.congrFun hr₂))),
          .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun hr₁) (.congrFun hr₂) (.congrArg (.congrFun hr₂))),
          .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.congrFun hr₁) (.congrFun (.congrFun hr₂))),
          .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) (.congrFun hr₁) (.congr (.congrFun hr₂) (.congrFun hr₁))),
          .single (by constructor)⟩
      | .point 0 hn hr =>
        exact ⟨_, .single (hr.congrFun.mk_point (n := ⟨0, by grind⟩)), .single (by constructor)⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) hr.congrFun hr.congrFun.congrArg), .single (by constructor)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single (hr.congrFun.congrFun.mk_point (n := ⟨2, by grind⟩)), .single (by constructor)⟩
    | congrArg h =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg h) (.congrArg h) (.congr (.congrArg h) (.congrArg h))),
        .single (by constructor)⟩
    | pair => exact ⟨_, .refl, .refl⟩
    | point | point₂ | point₃ => grind
  case evalc =>
    cases h₂ with
    | point | point₂ | point₃ => grind
    | congr hr hrx =>
      match hr, hrx with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point 0 hn hrx =>
        exact ⟨_, .single (.congrFun (.congrFun hr₃)), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point 1 hn hrx =>
        exact ⟨_, .single (.congrFun (.congr hr₃ hrx)), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point 2 hn hrx =>
        exact ⟨_, .single (.congr (.congrFun hr₃) hrx), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congr hr₃ hr₅)), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrFun hr₃) hr₅), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congr hr₃ hr₄) hr₅), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congr hr₃ hr₅) hr₆), .single (by constructor)⟩
      --
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point 0 hn hrx =>
        exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point 1 hn hrx =>
        exact ⟨_, .single (.congrFun (.congrArg hrx)), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point 2 hn hrx =>
        exact ⟨_, .single (.congrArg hrx), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congrArg hr₅)), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrArg hr₅), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrArg hr₄) hr₅), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congrArg hr₅) hr₆), .single (by constructor)⟩
      --
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point 0 hn hrx =>
        exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point 1 hn hrx =>
        exact ⟨_, .single (.congrFun (.congr hr₂ hrx)), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point 2 hn hrx =>
        exact ⟨_, .single (.congr (.congrFun hr₂) hrx), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congr hr₂ hr₅)), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrFun hr₂) hr₅), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congr hr₂ hr₄) hr₅), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congr hr₂ hr₅) hr₆), .single (by constructor)⟩
      --
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point 0 hn hrx =>
        exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point 1 hn hrx =>
        exact ⟨_, .single (.congrFun (.congr hr₂ hrx)), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point 2 hn hrx =>
        exact ⟨_, .single (.congr (.congrFun hr₂) hrx), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congr hr₂ hr₅)), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrFun hr₂) hr₅), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congr hr₂ hr₄) hr₅), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congr hr₂ hr₅) hr₆), .single (by constructor)⟩
      --
      | .point 2 hn hr, .point 0 hn₂ hrx =>
        exact ⟨_, .single hr.congrFun.congrFun, .single .evalc⟩
      | .point 2 hn hr, .point 1 hn₂ hrx =>
        exact ⟨_, .single (.congrFun (.congr hr hrx)), .single .evalc⟩
      | .point 2 hn hr, .point 2 hn₂ hrx =>
        exact ⟨_, .single (.congr (.congrFun hr) hrx), .single .evalc⟩
      | .point 2 hn₀ hr, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congr hr hr₅)), .single .evalc⟩
      | .point 2 hn₀ hr, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrFun hr) hr₅), .single .evalc⟩
      | .point 2 hn₀ hr, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congr hr hr₄) hr₅), .single .evalc⟩
      | .point 2 hn₀ hr, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congr hr hr₅) hr₆), .single .evalc⟩
      --
      | .point 0 hn hr, .point 0 hn₂ hrx =>
        exact ⟨_, .refl, .single .evalc⟩
      | .point 0 hn hr, .point 1 hn₂ hrx =>
        exact ⟨_, .single (.congrFun (.congrArg hrx)), .single .evalc⟩
      | .point 0 hn hr, .point 2 hn₂ hrx =>
        exact ⟨_, .single (.congrArg hrx), .single .evalc⟩
      | .point 0 hn₀ hr, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congrArg hr₅)), .single .evalc⟩
      | .point 0 hn₀ hr, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrArg hr₅), .single .evalc⟩
      | .point 0 hn₀ hr, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrArg hr₄) hr₅), .single .evalc⟩
      | .point 0 hn₀ hr, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congrArg hr₅) hr₆), .single .evalc⟩
      --
      | .point 1 hn hr, .point 0 hn₂ hrx =>
        exact ⟨_, .refl, .single .evalc⟩
      | .point 1 hn hr, .point 1 hn₂ hrx =>
        exact ⟨_, .single (.congrFun (.congrArg hrx)), .single .evalc⟩
      | .point 1 hn hr, .point 2 hn₂ hrx =>
        exact ⟨_, .single (.congrArg hrx), .single .evalc⟩
      | .point 1 hn₀ hr, .point₂ 0 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrFun (.congrArg hr₅)), .single .evalc⟩
      | .point 1 hn₀ hr, .point₂ 0 1 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congrArg hr₅), .single .evalc⟩
      | .point 1 hn₀ hr, .point₂ 1 0 hn₄ hn₅ hr₄ hr₅ =>
        exact ⟨_, .single (.congr (.congrArg hr₄) hr₅), .single .evalc⟩
      | .point 1 hn₀ hr, .point₃ 0 0 0 hn₄ hn₅ hn₆ hr₄ hr₅ hr₆ =>
        exact ⟨_, .single (.congr (.congrArg hr₅) hr₆), .single .evalc⟩
    | congrFun hr =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (.congrFun (.congrFun hr₃)), .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.congrFun (.congrFun hr₂)), .single (by constructor)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single hr.congrFun.congrFun, .single .evalc⟩
      | .point 0 hn hr | .point 1 hn hr => exact ⟨_, .refl, .single .evalc⟩
    | congrArg hr =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.congrFun (.congrArg hr₂)), .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.congrArg hr₂), .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (.congr (.congrArg hr₁) hr₂), .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (.congr (.congrArg hr₂) hr₃), .single (by constructor)⟩
      | .point 0 hn hr =>
        exact ⟨_, .refl, .single .evalc⟩
      | .point 1 hn hr =>
        exact ⟨_, .single hr.congrArg.congrFun, .single .evalc⟩
      | .point 2 hn hr => exact ⟨_, .single hr.congrArg, .single .evalc⟩
    | evalc => exact ⟨_, .refl, .refl⟩
  case quot =>
    cases h₂ with
    | quot => exact ⟨_, .refl, .refl⟩
    | congrFun h =>
      match h with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single hr₂, .single (by constructor)⟩
      | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 1 hn hr => exact ⟨_, .single hr, .single (by constructor)⟩
    | congrArg h => exact ⟨_, .refl, .single (by constructor)⟩
    | point | point₃ | point₂ => grind
    | congr hr₁ hr₃ =>
      match hr₁ with
      | .point 0 hn hr₁ => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 1 hn hr₁ => exact ⟨_, .single hr₁, .single (by constructor)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single hr₂, .single (by constructor)⟩
  case id =>
    cases h₂ with
    | congr hr₁ hr₂ =>
      have ⟨_, h⟩ := hr₁.elim_point₁
      cases h.left
      exact ⟨_, .single hr₂, .single (by constructor)⟩
    | congrFun hr =>
      have ⟨_, h⟩ := hr.elim_point₁
      cases h.left
      exact ⟨_, .refl, .single (by constructor)⟩
    | congrArg hr => exact ⟨_, .single hr, .single (by constructor)⟩
    | point | point₂ | point₃ => grind
    | id => exact ⟨_, .refl, .refl⟩
  case fstc | sndc =>
    cases h₂ with
    | congrFun hr =>
      have ⟨_, h⟩ := hr.elim_point₁
      cases h.left
      exact ⟨_, .refl, .single (by constructor)⟩
    | congrArg hr =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₁, .single (by constructor)⟩
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        first
        | exact ⟨_, .single hr₁, .single (by constructor)⟩
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .single hr₃, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 2 hn hr
      | .point 1 hn hr =>
        first
        | exact ⟨_, .single hr, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
    | point₂ | point₃ | point => grind
    | congr hr₁ hr₂ =>
      have ⟨_, h⟩ := hr₁.elim_point₁
      cases h.left
      match hr₂ with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single hr₁, .single (by constructor)⟩
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        first
        | exact ⟨_, .single hr₁, .single (by constructor)⟩
        | exact ⟨_, .single hr₂, .single (by constructor)⟩
        | exact ⟨_, .single hr₃, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
      | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 2 hn hr
      | .point 1 hn hr =>
        first
        | exact ⟨_, .single hr, .single (by constructor)⟩
        | exact ⟨_, .refl, .single (by constructor)⟩
    | _ => exact ⟨_, .refl, .refl⟩
  case eq_mk =>
    match h₂ with
    | .eq_mk => exact ⟨_, .refl, .refl⟩
    --
    | .congr (.congrArg hr₁) hr₂ =>
      exact ⟨_, .single (.point₂ 1 0 (by grind) (by grind) hr₁ hr₂),
        .single (by constructor)⟩
    | .congr (.congrFun (.congrArg hr₁)) hr₂ =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.congrArg hr₁) hr₂),
        .single (by constructor)⟩
    | .congr (.congrFun (.congrFun (.point 0 hn hr₁))) hr₂ =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.congrFun hr₁) hr₂),
        .single (by constructor)⟩
    | .congr (.congrFun (.congr (.point 0 hn hr₁) hr₂)) hr₃ =>
      exact ⟨_, .single (.point₂ 0 1 (by grind) (by grind) (.congr hr₁ hr₂) hr₃),
        .single (by constructor)⟩
    | .congr (.congr (.congrArg hr₁) hr₂) hr₃ =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrArg hr₁) hr₂ hr₃),
        .single (by constructor)⟩
    | .congr (.congr (.congrFun (.point 0 hn hr₁)) hr₂) hr₃ =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun hr₁) hr₂ hr₃),
        .single (by constructor)⟩
    | .congr (.congr (.congr (.point 0 hn hr₁) hr₂) hr₃) hr₄ =>
      exact ⟨_, .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congr hr₁ hr₂) hr₃ hr₄),
        .single (by constructor)⟩
    --
    | .congrArg h =>
      exact ⟨_, .single (.point 2 (by grind) h), .single (by constructor)⟩
    | .congrFun (.congrArg h) =>
      exact ⟨_, .single (.point 1 (by grind) h), .single (by constructor)⟩
    | .congrFun (.congrFun (.congrArg h)) =>
      exact ⟨_, .single (.point 0 (by grind) (.congrArg h)), .single (by constructor)⟩
    | .congrFun (.congrFun (.congrFun (.point 0 hn hr₁))) =>
      exact ⟨_, .single (.point 0 (by grind) (.congrFun hr₁)), .single (by constructor)⟩
    | .congrFun (.congr (.congrFun (.point 0 hn hr₁)) hr₂) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congrFun hr₁) hr₂), .single (by constructor)⟩
    | .congrFun (.congr (.congrArg hr₁) hr₂) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congrArg hr₁) hr₂), .single (by constructor)⟩
    | .congrFun (.congr (.congr (.point 0 hn hr₁) hr₂) hr₃) =>
      exact ⟨_, .single (.point₂ 0 0 (by grind) (by grind) (.congr hr₁ hr₂) hr₃), .single (by constructor)⟩
    | .congrFun (.congrFun (.congr (.point 0 hn hr₁) hr₂)) =>
      exact ⟨_, .single (.point 0 (by grind) (.congr hr₁ hr₂)), .single (by constructor)⟩
  case comp =>
    cases h₂ with
    | congrFun hr =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (.congr hr₁ (.congrFun hr₂)), .single (by constructor)⟩
      | .point 0 hn hr => exact ⟨_, .single hr.congrFun, .single (by constructor)⟩
      | .point 1 hn hr => exact ⟨_, .single hr.congrFun.congrArg, .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .single hr.congrArg.congrArg, .single (by constructor)⟩
    | congr hr₁ hrx =>
      match hr₁ with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (.congr hr₁ (.congr hr₂ hrx)), .single (by constructor)⟩
      | .point 0 hn hr => exact ⟨_, .single (.congr hr (.congrArg hrx)), .single (by constructor)⟩
      | .point 1 hn hr => exact ⟨_, .single (.congrArg (.congr hr hrx)), .single (by constructor)⟩
    | point₂ | point₃ | point => grind
    | _ => exact ⟨_, .refl, .refl⟩
  case curr =>
    cases h₂ with
    | congrFun hr =>
      cases hr with
      | congr hr₁ hrx =>
        match hr₁ with
        | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congrArg (.point₂ 0 0 (by grind) (by grind) hr₂ hrx)), .single (by constructor)⟩
        | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congr hr₂ (.point 1 (by grind) hrx)), .single (by constructor)⟩
        | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congr hr₂ (.point₂ 0 0 (by grind) (by grind) hr₁ hrx)), .single (by constructor)⟩
        | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
          exact ⟨_, .single (.congr hr₃ (.point₂ 0 0 (by grind) (by grind) hr₂ hrx)), .single (by constructor)⟩
        | .point 0 hn hr => exact ⟨_, .single (.congrArg (.point 1 (by grind) hrx)), .single (by constructor)⟩
        | .point 1 hn hr => exact ⟨_, .single (.congrArg (.point₂ 0 0 (by grind) (by grind) hr hrx)), .single (by constructor)⟩
        | .point 2 hn hr => exact ⟨_, .single (.congr hr (.point 1 (by grind) hrx)), .single (by constructor)⟩
      | congrFun hr =>
        match hr with
        | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congrArg (.point 0 (by grind) hr₂)), .single (by constructor)⟩
        | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congrFun hr₂), .single (by constructor)⟩
        | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (.congr hr₂ (.point 0 (by grind) hr₁)), .single (by constructor)⟩
        | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
          exact ⟨_, .single (.congr hr₃ (.point 0 (by grind) hr₂)), .single (by constructor)⟩
        | .point 0 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
        | .point 1 hn hr => exact ⟨_, .single (Red.point 0 (by grind) hr).congrArg, .single (by constructor)⟩
        | .point 2 hn hr => exact ⟨_, .single hr.congrFun, .single (by constructor)⟩
      | point₂ | point₃ | point => grind
      | congrArg hr =>
        exact ⟨_, .single (.congrArg (Red.point 1 (by grind) hr)), .single (by constructor)⟩
    | congrArg hr =>
      exact ⟨_, .single (.congrArg (Red.point 2 (by grind) hr)), .single (by constructor)⟩
    | congr hr₁ hry =>
      match hr₁ with
      | .congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hrx =>
        exact ⟨_, .single (.congrArg (.point₃ 0 0 0 (by grind) (by grind) (by grind) hr₂ hrx hry)), .single (by constructor)⟩
      | .congr (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) hrx =>
        exact ⟨_, .single (.congr hr₂ (.point₂ 1 0 (by grind) (by grind) hrx hry)), .single (by constructor)⟩
      | .congr (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) hrx =>
        exact ⟨_, .single (.congr hr₂ (.point₃ 0 0 0 (by grind) (by grind) (by grind) hr₁ hrx hry)), .single (by constructor)⟩
      | .congr (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) hrx =>
        exact ⟨_, .single (.congr hr₃ (.point₃ 0 0 0 (by grind) (by grind) (by grind) hr₂ hrx hry)), .single (by constructor)⟩
      | .congr (.point 0 hn hr) hrx =>
        exact ⟨_, .single (.congrArg (.point₂ 1 0 (by grind) (by grind) hrx hry)), .single (by constructor)⟩
      | .congr (.point 1 hn hr) hrx =>
        exact ⟨_, .single (.congrArg (.point₃ 0 0 0 (by grind) (by grind) (by grind) hr hrx hry)), .single (by constructor)⟩
      | .congr (.point 2 hn hr) hrx =>
        exact ⟨_, .single (.congr hr (.point₂ 1 0 (by grind) (by grind) hrx hry)), .single (by constructor)⟩
      | .congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) =>
        exact ⟨_, .single (.congrArg (.point₂ 0 1 (by grind) (by grind) hr₂ hry)), .single (by constructor)⟩
      | .congrFun (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) =>
        exact ⟨_, .single (.congr hr₂ (.point 2 (by grind) hry)), .single (by constructor)⟩
      | .congrFun (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) =>
        exact ⟨_, .single (.congr hr₂ (.point₂ 0 1 (by grind) (by grind) hr₁ hry)), .single (by constructor)⟩
      | .congrFun (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) =>
        exact ⟨_, .single (.congr hr₃ (.point₂ 0 1 (by grind) (by grind) hr₂ hry)), .single (by constructor)⟩
      | .congrFun (.point 0 hn hr) =>
        exact ⟨_, .single (.congrArg (.point 2 (by grind) hry)), .single (by constructor)⟩
      | .congrFun (.point 1 hn hr) =>
        exact ⟨_, .single (.congrArg (.point₂ 0 1 (by grind) (by grind) hr hry)), .single (by constructor)⟩
      | .congrFun (.point 2 hn hr) =>
        exact ⟨_, .single (.congr hr (.point 2 (by grind) hry)), .single (by constructor)⟩
      | .congrArg hrx =>
        exact ⟨_, .single (.congrArg (.point₂ 1 0 (by grind) (by grind) hrx hry)), .single (by constructor)⟩
    | point₂ | point₃ | point => grind
    | _ => exact ⟨_, .refl, .refl⟩
  case congrArg hr ih =>
    rename_i x x' f
    cases h₂
    case congr =>
      expose_names
      have ⟨_, h₁, h₂⟩ := ih h_1
      exact ⟨_, congr'_refl (.single h) h₁, congr'_refl .refl h₂⟩
    case eq_mk =>
      exact ⟨_, .single (by constructor), .single (.point 2 (by grind) (by assumption))⟩
    case sigma =>
      exact ⟨_, .single .sigma, .single (.point₂ 0 0 (by grind) (by grind) (.congrArg hr) (.congrArg hr))⟩
    case ind_bool_true | ind_bool_false =>
      nomatch hr
    case point₂ | point₃ | point h => grind only [point_arity]
    case swap =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single .swap, .single (.point₂ 1 0 (by grind) (by grind) hr₃ hr₂)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single .swap, .single (.point 2 (by grind) hr₂)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single .swap, .single (.point₂ 1 0 (by grind) (by grind) hr₂ hr₁)⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single .swap, .single (.point 1 (by grind) hr₂)⟩
      | .point 0 hn h =>
        exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn h =>
        exact ⟨_, .single (by constructor), .single (.point 2 (by grind) h)⟩
      | .point 2 hn h =>
        exact ⟨_, .single (by constructor), .single (.point 1 (by grind) h)⟩
    case eql =>
      exact ⟨_, .single (by constructor), (.single (.point₂ 1 0 (by grind) (by grind) hr hr))⟩
    case pair =>
      exact ⟨_, .single (by constructor),
                .single (.point₃ 0 0 0 (by grind) (by grind) (by grind)
                  (.congrArg hr)
                  (.congrArg hr)
                  (.congr (.congrArg hr) (.congrArg hr)))⟩
    case evalc =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (by constructor), .single (.congr (.congrArg hr₂) hr₃)⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₂))⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.congrArg hr₂)⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.congr (.congrArg hr₁) hr₂)⟩
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn hr => exact ⟨_, .single (by constructor), .single hr.congrArg.congrFun⟩
      | .point 2 hn hr => exact ⟨_, .single (by constructor), .single hr.congrArg⟩
    case quot => exact ⟨_, .single (by constructor), .refl⟩
    case id => exact ⟨_, .single (by constructor), .single (by assumption)⟩
    case sndc | fstc =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        first
        | exact ⟨_, .single (by constructor), .single hr₂⟩
        | exact ⟨_, .single (by constructor), .single hr₃⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single (by constructor), .refl⟩
        | exact ⟨_, .single (by constructor), .single hr₂⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single (by constructor), .refl⟩
        | exact ⟨_, .single (by constructor), .single hr₂⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        first
        | exact ⟨_, .single (by constructor), .refl⟩
        | exact ⟨_, .single (by constructor), .single hr₁⟩
        | exact ⟨_, .single (by constructor), .single hr₂⟩
      | .point 0 hn hr | .point 1 hn hr | .point 2 hn hr =>
        first
        | exact ⟨_, .single (by constructor), .refl⟩
        | exact ⟨_, .single (by constructor), .single (by assumption)⟩
    case comp =>
      exact ⟨_, .single (by constructor), .single hr.congrArg.congrArg⟩
    case curr => exact ⟨_, .single (by constructor), .single (.congrArg (.point 2 (by grind) (by assumption)))⟩
    case congrFun hr => exact ⟨_, .single (.congrFun hr), .single (.congrArg (by assumption))⟩
    case congrArg hr =>
      have ⟨_, h₁, h₂⟩ := ih hr
      exact ⟨_, congrArg'_refl h₁, congrArg'_refl h₂⟩
  case congrFun hr ih =>
    rename_i f f' x
    cases h₂
    <;> (try (
      have ⟨p', heq, hrp⟩ := hr.elim_point₁
      dcc_simp at heq; dcc_simp at hrp
      cases heq))
    case congr =>
      expose_names
      have ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, congr'_refl h₁ (.single h_1), congr'_refl h₂ .refl⟩
    case sigma =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single .sigma, .single (.point₂ 0 0 (by point_arity) (by point_arity) (.congrFun hr₁) (.congrFun hr₂))⟩
      | .point 0 hn h => exact ⟨_, .single .sigma, .single (.point 0 (by point_arity) (.congrFun h))⟩
      | .point 1 hn h => exact ⟨_, .single .sigma, .single (.point 1 (by point_arity) (.congrFun h))⟩
    case eq_mk =>
      match hr with
      | (.congr (.congrFun (.point 0 hn hr₁)) hr₂) =>
        exact ⟨_, .single (by constructor), .single (.point₂ 0 0 (by grind) (by grind) (.congrFun hr₁) hr₂)⟩
      | (.congr (.congrArg hr₁) hr₂) =>
        exact ⟨_, .single (by constructor), .single (.point₂ 0 0 (by grind) (by grind) (.congrArg hr₁) hr₂)⟩
      | (.congr (.congr (.point 0 hn hr₁) hr₂) hr₃) =>
        exact ⟨_, .single (by constructor), .single (.point₂ 0 0 (by grind) (by grind) (.congr hr₁ hr₂) hr₃)⟩
      | (.congrFun (.congr (.point 0 hn hr₁) hr₂)) =>
        exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.congr hr₁ hr₂))⟩
      | (.congrFun (.congrFun (.point 0 hn h))) =>
        exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.congrFun h))⟩
      | (.congrFun (.congrArg h)) =>
        exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.congrArg h))⟩
      | (.congrArg h) =>
        exact ⟨_, .single (by constructor), .single (.point 1 (by grind) h)⟩
    case point₂ | point₃ | point => grind
    case ind_bool_true =>
      match hr with
      | .congrArg hr =>
        exact ⟨_, .single .ind_bool_true, .single (.congrFun (.congrArg hr))⟩
      | (.congr (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₂ hr₄))⟩
      | (.congr (.point 0 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point 1 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr h hr₄))⟩
      | (.congr (.point 2 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₂ hr₄))⟩
      | (.congr (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₁ hr₄))⟩
      | (.congrFun (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
      | (.congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
      | (.congrFun (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .refl⟩
      | (.congrFun (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₁))⟩
      | .congrFun (.point 0 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .refl⟩
      | .congrFun (.point 1 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .single (.congrFun (.congrFun hr))⟩
      | .congrFun (.point 2 hn hr) =>
        exact ⟨_, .single .ind_bool_true, .refl⟩
    case ind_bool_false =>
      match hr with
      | .congrArg hr =>
        exact ⟨_, .single .ind_bool_false, .single (.congrFun (.congrArg hr))⟩
      | .congrFun (.point 0 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .refl⟩
      | .congrFun (.point 2 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .single (.congrFun (.congrFun hr))⟩
      | .congrFun (.point 1 hn hr) =>
        exact ⟨_, .single .ind_bool_false, .refl⟩
      | (.congr (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₃ hr₄))⟩
      | (.congr (.point 0 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point 2 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr h hr₄))⟩
      | (.congr (.point 1 hn h) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₂ hr₄))⟩
      | (.congr (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrArg hr₄))⟩
      | (.congr (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂) hr₄) =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congr hr₂ hr₄))⟩
      | (.congrFun (.point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₃))⟩
      | (.congrFun (.point₂ 0 0 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .refl⟩
      | (.congrFun (.point₂ 0 1 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
      | (.congrFun (.point₂ 1 0 hn₁ hn₂ hr₁ hr₂)) =>
        dcc_simp
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
    case swap =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single .swap, .single (.point 0 (by grind) (.point₂ 0 0 (by point_arity) (by point_arity) hr₂ hr₁))⟩
      | .point 0 hn h =>
        exact ⟨_, .single .swap, (.single (.point 0 (by grind) (.point 1 (by simp [points, point_arity, Vector.get]) h)))⟩
      | .point 1 hn h =>
        exact ⟨_, .single .swap, (.single (.point 0 (by grind) (.point 0 (by simp [points, point_arity, Vector.get]) h)))⟩
    case eql =>
      match hr with
      | .congr (.point 0 hn hr₁) hr₂ => exact ⟨_, .single .eql, .single (.point 0 (by grind) (.congr hr₁ hr₂))⟩
      | .point n hn hr =>
        grind only [point_arity]
      | .congrFun (.point 0 hn hr) => exact ⟨_, .single .eql, .single (.point 0 (by grind) (.congrFun hr))⟩
      | .congrArg hr => exact ⟨_, .single .eql, .single (.point 0 (by grind) (.congrArg hr))⟩
    case pair =>
      match hr with
      | .point 0 hn hr =>
        exact ⟨_, .single (by constructor), .single (hr.congrFun.mk_point (n := ⟨0, by grind⟩))⟩
      | .point 1 hn hr =>
        exact ⟨_, .single (by constructor), .single (.point₂ 1 0 (by grind) (by grind) hr.congrFun hr.congrFun.congrArg)⟩
      | .point 2 hn hr =>
        exact ⟨_, .single (by constructor), .single (hr.congrFun.congrFun.mk_point (n := ⟨2, by grind⟩))⟩
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (by constructor), .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun hr₁) (.congrFun hr₂) (.congr (.congrFun hr₃) (.congrFun hr₂)))⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.point₃ 0 0 0 (by grind) (by grind) (by grind) (.congrFun hr₁) (.congrFun hr₂) (.congrArg (.congrFun hr₂)))⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.point₂ 0 1 (by grind) (by grind) (.congrFun hr₁) (.congrFun (.congrFun hr₂)))⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.point₂ 1 0 (by grind) (by grind) (.congrFun hr₁) (.congr (.congrFun hr₂) (.congrFun hr₁)))⟩
    case evalc =>
      match hr with
      | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₃))⟩
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .refl⟩
      | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
      | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
        exact ⟨_, .single (by constructor), .single (.congrFun (.congrFun hr₂))⟩
      | .point 2 hn hr =>
        exact ⟨_, .single .evalc, .single hr.congrFun.congrFun⟩
      | .point 0 hn hr | .point 1 hn hr => exact ⟨_, .single .evalc, .refl⟩
    case quot =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (by constructor), .single hr₂⟩
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
      | .point 1 hn hr => exact ⟨_, .single (by constructor), .single hr⟩
    case id | fstc | sndc =>
      match hr with
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
    case comp =>
      match hr with
      | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ => exact ⟨_, .single (by constructor), .single (.congr hr₁ (.congrFun hr₂))⟩
      | .point 0 hn hr => exact ⟨_, .single (by constructor), .single hr.congrFun⟩
      | .point 1 hn hr => exact ⟨_, .single (by constructor), .single hr.congrFun.congrArg⟩
    case curr =>
      cases hr with
      | congr hr₁ hrx =>
        match hr₁ with
        | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congrArg (.point₂ 0 0 (by grind) (by grind) hr₂ hrx))⟩
        | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congr hr₂ (.point 1 (by grind) hrx))⟩
        | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congr hr₂ (.point₂ 0 0 (by grind) (by grind) hr₁ hrx))⟩
        | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
          exact ⟨_, .single (by constructor), .single (.congr hr₃ (.point₂ 0 0 (by grind) (by grind) hr₂ hrx))⟩
        | .point 0 hn hr => exact ⟨_, .single (by constructor), .single (.congrArg (.point 1 (by grind) hrx))⟩
        | .point 1 hn hr => exact ⟨_, .single (by constructor), .single (.congrArg (.point₂ 0 0 (by grind) (by grind) hr hrx))⟩
        | .point 2 hn hr => exact ⟨_, .single (by constructor), .single (.congr hr (.point 1 (by grind) hrx))⟩
      | congrFun hr =>
        match hr with
        | .point₂ 0 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congrArg (.point 0 (by grind) hr₂))⟩
        | .point₂ 0 1 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congrFun hr₂)⟩
        | .point₂ 1 0 hn₁ hn₂ hr₁ hr₂ =>
          exact ⟨_, .single (by constructor), .single (.congr hr₂ (.point 0 (by grind) hr₁))⟩
        | .point₃ 0 0 0 hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ =>
          exact ⟨_, .single (by constructor), .single (.congr hr₃ (.point 0 (by grind) hr₂))⟩
        | .point 0 hn hr => exact ⟨_, .single (by constructor), .refl⟩
        | .point 1 hn hr => exact ⟨_, .single (by constructor), .single (Red.point 0 (by grind) hr).congrArg⟩
        | .point 2 hn hr => exact ⟨_, .single (by constructor), .single hr.congrFun⟩
      | point₂ | point₃ | point => grind
      | congrArg hr =>
        exact ⟨_, .single (by constructor), .single (.congrArg (Red.point 1 (by grind) hr))⟩
    case congrFun hr₂ =>
      have ⟨_, ha, hb⟩ := ih hr₂
      exact ⟨_, congrFun'_refl ha, congrFun'_refl hb⟩
    case congrArg hr => exact ⟨_, .single (.congrArg (by assumption)), .single (.congrFun (by assumption))⟩

end Nonlinear

end Expr
