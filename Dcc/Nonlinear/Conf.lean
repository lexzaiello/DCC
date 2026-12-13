import Dcc.Ast
import Dcc.Ast.Points
import Dcc.Relation
import Dcc.Nonlinear.Red
import Mathlib.Tactic.IntervalCases

namespace Expr

macro "cases_and_arity" tm:Lean.Parser.Tactic.elimTarget : tactic =>
  `(tactic| (cases $tm; try (any_goals (cases_arity)); expose_names))

theorem lem_set_points₂_point_ar (heq : point_arity A = n) {l : Array Expr} (heq₂ : l.size = A.point_arity) : n = (A.set_points ⟨l, heq₂⟩).point_arity := by
  cases A
  <;> grind

theorem lem_set_points₂_eq {A : Expr} (heq : point_arity A = 2) : ((A.set_points ⟨#[x', y'], by simp_all⟩).set_points ⟨#[x'_1, y'_1], lem_set_points₂_point_ar (heq ▸ rfl) (heq ▸ rfl)⟩) = A.set_points ⟨#[x'_1, y'_1], by simp_all⟩ := by
  cases A
  <;> grind

theorem lem_set_points₃_eq {A : Expr} (heq : point_arity A = 3) : ((A.set_points ⟨#[x', y', z'], by simp_all⟩).set_points ⟨#[x'_1, y'_1, z'_1], lem_set_points₂_point_ar (heq ▸ rfl) (heq ▸ rfl)⟩) = A.set_points ⟨#[x'_1, y'_1, z'_1], by simp_all⟩ := by
  cases A
  <;> grind

theorem lem_get_points₃₁ {A : Expr} (heq : point_arity A = 3) : x' = (A.set_points ⟨#[x', y', z'], heq ▸ rfl⟩).points.get ⟨0, by rw [← lem_set_points₂_point_ar heq (heq ▸ rfl)]; simp⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

theorem lem_get_points₃₂ {A : Expr} (heq : point_arity A = 3) : y' = (A.set_points ⟨#[x', y', z'], heq ▸ rfl⟩).points.get ⟨1, by rw [← lem_set_points₂_point_ar heq (heq ▸ rfl)]; simp⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

theorem lem_get_points₃₃ {A : Expr} (heq : point_arity A = 3) : z' = (A.set_points ⟨#[x', y', z'], heq ▸ rfl⟩).points.get ⟨2, by rw [← lem_set_points₂_point_ar heq (heq ▸ rfl)]; simp⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

theorem lem_heq₃ {A : Expr} (heq_1 : point_arity A = 3) : (A.set_points ⟨#[(A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨0, by rw [← lem_set_points₂_point_ar heq_1 (heq_1 ▸ rfl)]; simp⟩, (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨1, by rw [← lem_set_points₂_point_ar heq_1 (heq_1 ▸ rfl)]; simp⟩, (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨2, by rw [← lem_set_points₂_point_ar heq_1 (heq_1 ▸ rfl)]; simp⟩], by simp_all⟩).point_arity = A.point_arity := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

open Dsl in
@[grind]
def literal_size (e : Expr) : ℕ :=
  match e with
  | DCC (=.Rec B C case_refl) => (B.literal_size + 1) + (C.literal_size + 1) + (case_refl.literal_size + 1)
  | DCC (W B C) => B.literal_size + C.literal_size + 2
  | DCC (W.Rec B C motive) => B.literal_size + C.literal_size + motive.literal_size + 3
  | DCC (W.Sup B C) => B.literal_size + C.literal_size + 2
  | DCC (: A x) => A.literal_size + x.literal_size + 2
  | DCC (Subst A x) => A.literal_size + x.literal_size + 2
  | DCC (Subst A B x) => A.literal_size + B.literal_size + x.literal_size + 3
  | DCC ∗ => 1
  | DCC 𝟙 => 1
  | DCC 𝟘 => 1
  | DCC (= A x y) => (A.literal_size + x.literal_size + y.literal_size) + 3
  | DCC (? m) => m.literal_size.succ
  | DCC 𝟙₂ => 1
  | DCC 𝟘₂ => 1
  | DCC 𝟚 => 1
  | DCC (𝟚.Rec motive x y) => motive.literal_size + x.literal_size + y.literal_size + 3
  | DCC (𝟘.Rec motive) => motive.literal_size + 2
  | DCC (Eql α)  => α.literal_size + 2
  | DCC (=' α)  => α.literal_size + 2
  | DCC (Refl α) => α.literal_size + 2
  | DCC Sort _m => 1
  | DCC (Σ α β) => α.literal_size + β.literal_size + 2
  | DCC (Σ' α β) => α.literal_size + β.literal_size + 2
  | DCC (`β x) => β.literal_size + x.literal_size + 2
  | DCC (,β x y) => β.literal_size + x.literal_size + y.literal_size + 3
  | DCC (Id α)      => α.literal_size + 2
  | DCC (Fst β)    => β.literal_size + 2
  | DCC (Snd β)    => β.literal_size + 2
  | DCC (Swap B C)    => B.literal_size + C.literal_size + 2
  | DCC (Π α β) => α.literal_size + β.literal_size + 2
  | DCC (∘ f g)  => f.literal_size + g.literal_size + 2
  | DCC (⟨,⟩β a b)   => β.literal_size + a.literal_size + a.literal_size + b.literal_size + 3
  | DCC (!Λ α β x) => α.literal_size + β.literal_size + x.literal_size + 3
  | DCC (Λ α β x) => α.literal_size + β.literal_size + x.literal_size + 4
  | DCC (Eval α β x) => α.literal_size + β.literal_size + x.literal_size + 3
  | DCC (!x)   => x.literal_size + 2
  | DCC (*x)   => x.literal_size + 2
  | DCC (&x)   => x.literal_size + 2
  | DCC (!<> x)   => x.literal_size + 2
  | DCC ($<> x)   => x.literal_size + 2
  | DCC (f x) => f.literal_size + x.literal_size
  | .hole _ => 1

theorem literal_size_pos : 0 < literal_size e := by
  induction e
  <;> grind

theorem point_literal_size_lt (n : ℕ) (hlt : n < point_arity e) : literal_size (e.points.get ⟨n, hlt⟩) < literal_size e := by
  cases e
  any_goals (
    dsimp [point_arity] at hlt
    interval_cases n
    any_goals (
      simp [points, Vector.get, literal_size]
      try omega))
  any_goals (grind [point_arity])

set_option maxHeartbeats 2000000 in
theorem ParRed.diamond (hr : A ⇒ᵦ B) (h_devel : Devel A A') : B ⇒ᵦ A' :=
  match heq : hr with
  | .point₁ heq hr₁ => by
    cases h_devel
    any_goals (grind [point_arity])
    expose_names
    have heq : (A.set_points ⟨#[x'], by simp_all⟩).point_arity = A.point_arity := by
      cases A
      <;> grind
    have heq₂ : x' = (A.set_points ⟨#[x'], by simp_all⟩).points[0] := by
      cases A
      any_goals (grind [point_arity])
      any_goals (simp [set_points, points])
    have heq₃ : (A.set_points ⟨#[(A.set_points ⟨#[x'], by simp_all⟩).points[0]], by simp_all⟩).point_arity = A.point_arity := by
      cases A
      <;> grind
    have hlt : literal_size (A.points.get ⟨0, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 0 (by rw [heq_1]; simp)
    have h := ParRed.point₁ (e := (A.set_points ⟨#[x'], by simp_all⟩)) (by simp_all) (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
    have heq₃ : ((A.set_points ⟨#[x'], by simp_all⟩).set_points ⟨#[x'_1], by simp_all⟩) = A.set_points ⟨#[x'_1], by simp_all⟩ := by
      cases A
      any_goals (cases_arity)
      any_goals (simp [set_points])
    exact (heq₃ ▸ h)
  | .point₂ heq hr₁ hr₂ => by
    cases h_devel
    any_goals (grind [point_arity])
    expose_names
    have heq : (A.set_points ⟨#[x', y'], by simp_all⟩).point_arity = A.point_arity := by
      cases A
      <;> grind
    have heq₂ : x' = (A.set_points ⟨#[x', y'], by simp_all⟩).points[0] := by
      cases A
      any_goals (cases_arity)
      any_goals (simp [set_points, points])
    have heq₃ : y' = (A.set_points ⟨#[x', y'], by simp_all⟩).points[1] := by
      cases A
      any_goals (cases_arity)
      any_goals (simp [set_points, points])
    have heq_size : #[x', y'].size = A.point_arity := by rw [heq_1]; rfl
    have heq₄ : (A.set_points ⟨#[(A.set_points ⟨#[x', y'], heq_size⟩).points[0], (A.set_points ⟨#[x', y'], heq_size⟩).points[1]], by simp_all⟩).point_arity = A.point_arity := by
      cases A
      any_goals (cases_arity)
      any_goals (simp [set_points, points]; try rfl)
    have hlt₁ : literal_size (A.points.get ⟨0, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 0 (by rw [heq_1]; simp)
    have hlt₂ : literal_size (A.points.get ⟨1, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 1 (by rw [heq_1]; simp)
    have h := ParRed.point₂ (e := (A.set_points ⟨#[x', y'], by simp_all⟩)) (by simp_all)
      (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
      (ParRed.diamond (heq₃ ▸ hr₂) (by assumption))
    have heq₅ : ((A.set_points ⟨#[x', y'], by simp_all⟩).set_points ⟨#[x'_1, y'_1], by simp_all⟩) = A.set_points ⟨#[x'_1, y'_1], by simp_all⟩ := lem_set_points₂_eq heq_1
    exact (heq₅ ▸ h)
  | .point₃ heq hr₁ hr₂ hr₃ => by
    cases h_devel
    case point₃ =>
      expose_names
      have heq : (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).point_arity = A.point_arity := (lem_set_points₂_point_ar rfl (heq_1 ▸ rfl)).symm
      have heq₂ : x' = (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨0, by rw [heq, heq_1]; simp⟩ := lem_get_points₃₁ heq_1
      have heq₃ : y' = (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨1, by rw [heq, heq_1]; simp⟩ := lem_get_points₃₂ heq_1
      have heq₄ : z' = (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨2, by rw [heq, heq_1]; simp⟩ := lem_get_points₃₃ heq_1
      have hlt : 2 < (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).point_arity := by rw [heq, heq_1]; simp
      have heq₅ : (A.set_points ⟨#[(A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨0, by rw [heq, heq_1]; simp⟩, (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨1, by rw [heq, heq_1]; simp⟩, (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).points.get ⟨2, hlt⟩], by simp [heq_1]⟩).point_arity = A.point_arity := lem_heq₃ heq_1
      have hlt₁ : literal_size (A.points.get ⟨0, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 0 (by rw [heq_1]; simp)
      have hlt₂ : literal_size (A.points.get ⟨1, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 1 (by rw [heq_1]; simp)
      have hlt₃ : literal_size (A.points.get ⟨2, by rw [heq_1]; simp⟩) < literal_size A := point_literal_size_lt 2 (by rw [heq_1]; simp)
      have h := ParRed.point₃ (e := (A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩)) (by rw [heq, heq_1])
        (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
        (ParRed.diamond (heq₃ ▸ hr₂) (by assumption))
        (ParRed.diamond (heq₄ ▸ hr₃) (by assumption))
      have heq₅ : ((A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).set_points ⟨#[x'_1, y'_1, z'_1], by rw [heq, heq_1]; rfl⟩) = A.set_points ⟨#[x'_1, y'_1, z'_1], by rw [heq_1]; rfl⟩ := lem_set_points₃_eq (by assumption)
      exact (heq₅ ▸ h)
    any_goals (cases_arity)
    case point₁ =>
      expose_names
      cases heq_1.symm.trans heq_2
    case point₂ =>
      expose_names
      cases heq_1.symm.trans heq_2
  | .refl_sort | .refl_top  | .refl_bot  | .refl_tintro
  | .refl_hole | .refl_bool | .refl_true | .refl_false
  | .refl_subst => by
    expose_names
    cases h; cases h_1
    cases h_devel
    case point₁ heq _ | point₂ heq _ | point₃ heq _ =>
      cases_arity
    any_goals (constructor)
  | .congr hr₁ hr₂ => by
    expose_names
    have hlt : literal_size A < 1 + literal_size f + literal_size x := by
      cases h
      cases h_1
      simp [literal_size]
    cases heq₃ : h_devel
    case id =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · have hlt₁ : literal_size x < literal_size A := by cases heq₁; grind
        constructor
        any_goals (exact ParRed.diamond (by assumption) (by assumption))
    case fstc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : literal_size a < literal_size A := by cases heq₁; grind
          apply ParRed.fstc
          expose_names
          any_goals (exact ParRed.diamond (by assumption) (by assumption))
    case sndc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : literal_size b < literal_size A := by cases heq₁; grind
          apply ParRed.sndc
          expose_names
          any_goals (exact ParRed.diamond (by assumption) (by assumption))
    case pair =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · constructor
        · expose_names
          have hlt : 1 + literal_size ((β.pair M N).points.get ⟨0, by simp [point_arity]⟩) + literal_size x < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            simp [literal_size]
            omega
          have hlt₁ : literal_size (((β.pair M N).points.get ⟨0, by simp [point_arity]⟩).app x) < literal_size A := by
            cases heq₁
            grind
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₂ : literal_size (((β.pair M N).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            grind
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₃ : literal_size (((β.pair M N).points.get ⟨2, by simp [point_arity]⟩).app x) < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            grind
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    case eql =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases h_2
        any_goals (cases_arity)
        have hlt₁ : (B_1.app x_1).literal_size < A.literal_size := by cases heq₁; grind
        have hlt₂ : x.literal_size < A.literal_size := by cases heq₁; grind
        constructor
        · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · exact ParRed.diamond (by assumption) (by assumption)
    case evalc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : (x.app y).literal_size < A.literal_size := by cases heq₁; grind
          have hlt₂ : z.literal_size < A.literal_size := by cases heq₁; grind
          constructor
          · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
          · exact ParRed.diamond (by assumption) (by assumption)
    case eq_mk =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases h_3
        any_goals (cases_arity)
        expose_names
        cases h_3
        any_goals (cases_arity)
        constructor
        · have hlt : literal_size ((B_1.eq_mk.points.get ⟨0, by simp [point_arity]⟩).app x_1) < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            grind
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt : literal_size y < literal_size A := by cases heq₁; grind
          exact ParRed.diamond (by assumption) (by assumption)
        · have hlt : literal_size x < literal_size A := by cases heq₁; grind
          exact ParRed.diamond (by assumption) (by assumption)
    case quot =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((β.quot x_1).points.get ⟨1, by simp [point_arity]⟩) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (by assumption) (by assumption)
    case ind_w =>
      cases_and_arity hr₁
      iterate 2 (cases_and_arity h_5)
      cases_and_arity hr₂
      iterate 3 (cases_and_arity h_10)
      have hlt : literal_size e < literal_size A := by
        cases heq₁
        grind
      have hlt₂ : literal_size y < literal_size A := by
        cases heq₁
        grind
      have hlt₃ : literal_size f < literal_size A := by
        cases heq₁
        grind
      have hlt₄ : literal_size x < literal_size A := by
        cases heq₁
        grind
      have hlt₅ : literal_size (B_1.ind_w C motive) < literal_size A := by
        cases heq₁
        grind
      have ha := ParRed.diamond (by assumption) h
      have hb := ParRed.diamond (by assumption) h_1
      have hc := ParRed.diamond (by assumption) h_2
      have hd := ParRed.diamond (by assumption) h_3
      have he := ParRed.diamond (.point₃ (by simp [point_arity]) (by assumption) (by assumption) (by assumption)) h_4
      apply ParRed.ind_w
      <;> assumption
    case ind_eq =>
      cases_and_arity hr₁
      iterate 3 (
        expose_names
        cases h_4
        any_goals (cases_arity))
      cases_and_arity hr₂
      iterate 2 (
        expose_names
        cases h_10
        any_goals (cases_arity))
      have hlt₁ : literal_size case_refl < literal_size A := by
        cases heq₁
        grind
      have hlt₂ : literal_size env < literal_size A := by
        cases heq₁
        grind
      have hlt₃ : literal_size x < literal_size A := by
        cases heq₁
        grind
      have hlt₄ : literal_size ((B₂.refl.app env₂).app x₃) < literal_size A := by
        cases heq₁
        grind
      have ha := ParRed.diamond (by assumption) h
      have hb := ParRed.diamond (by assumption) h_1
      have hc := ParRed.diamond (by assumption) h_2
      have hd := ParRed.diamond (.congr (.congr (.point₁ rfl (by assumption)) (by assumption)) (by assumption)) h_3
      apply ParRed.ind_eq
      <;> assumption
    case ind_bool_false | ind_bool_true =>
      cases hr₁
      any_goals (cases_arity)
      expose_names
      cases h_1
      any_goals (cases_arity)
      cases hr₂
      any_goals (cases_arity)
      · constructor
        · have hlt₁ : literal_size (((motive.ind_bool x y).points.get ⟨2, by simp [point_arity]⟩).app env) < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            grind
          have hlt₂ : literal_size (((motive.ind_bool x y).points.get ⟨1, by simp [point_arity]⟩).app env) < literal_size A := by
            cases heq₁
            simp [points, Vector.get]
            grind
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    case comp =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((x_1.comp y).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size ((x_1.comp y).points.get ⟨0, by simp [point_arity]⟩) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (by assumption) (by assumption)
    case curr =>
      cases hr₁
      any_goals (cases_arity)
      expose_names
      cases h_2
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((α.curr β x_1).points.get ⟨2, by simp [point_arity]⟩) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (by assumption) (by assumption)
      · expose_names
        have hlt : literal_size (β.mkc y x) < literal_size A := by
          cases heq₁
          simp [literal_size]
          grind
        exact ParRed.diamond (.point₃ (e := (β.mkc y x)) rfl (by assumption) (by assumption) (by assumption)) (by assumption)
    case sigma =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨0, by simp [point_arity]⟩).app x) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases heq₁
          simp [points, Vector.get]
          grind
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    case congr =>
      expose_names
      constructor
      · have hlt : literal_size f < literal_size (f.app x) := by
          have x_pos := literal_size_pos (e := x)
          match heq : literal_size x with
          | .zero
          | .succ n => grind
        exact ParRed.diamond (by assumption) (by assumption)
      · have hlt : literal_size x < literal_size (f.app x) := by
          have f_pos := literal_size_pos (e := f)
          match heq : literal_size f with
          | .zero
          | .succ n => grind
        exact ParRed.diamond (by assumption) (by assumption)
    case point₁ | point₂ | point₃ => grind [point_arity]
  | .ind_w hr₁ hr₂ hr₃ hr₄ hr₅ => by
    cases h_devel
    case ind_w =>
      constructor
      any_goals (try simp_all)
      · constructor
        · constructor
          any_goals (exact ParRed.diamond (by assumption) (by assumption))
        · exact ParRed.diamond (by assumption) (by assumption)
      · constructor
        · constructor
          · constructor
            · exact ParRed.diamond (by assumption) (by assumption)
            · exact ParRed.diamond (by assumption) (by assumption)
          · exact ParRed.diamond (by assumption) (by assumption)
        · exact ParRed.diamond (by assumption) (by assumption)
        · grind
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
  | .eq_mk hr₁ hr₂ hr₃
  | .comp hr₁ hr₂
  | .curr hr₁ hr₂ | .sigma hr₁ hr₂
  | .evalc hr₁ hr₂ | .eql hr₁ hr₂ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      constructor
      any_goals (
        try simp_all
        try (exact ParRed.diamond (by assumption) (by assumption))
        try rfl)
  | .ind_eq hr₁ hr₂ hr₃ hr₄ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      expose_names
      have ha := ParRed.diamond (by assumption) h_2
      have hb := ParRed.diamond (by assumption) h_3
      have hc := ParRed.diamond (by assumption) h_4
      have hd := ParRed.diamond (by assumption) h_5
      constructor
      · constructor
        · constructor
          <;> assumption
        · assumption
      · assumption
  | .fstc hr₁ | .sndc hr₁ | .quot hr₁ | .id hr₁ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ => exact hr₁.diamond (by assumption)
  | .ind_bool_true hr₁ | .ind_bool_false hr₁ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      constructor
      · exact ParRed.diamond (by assumption) (by assumption)
      · exact .refl
  | .pair hr₁ hr₂ hr₃ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      constructor
      any_goals (exact ParRed.diamond (by assumption) (by assumption))
      · apply ParRed.congr
        <;> (exact ParRed.diamond (by assumption) (by assumption))
      rfl
termination_by (literal_size A, literal_size B)

end Expr

