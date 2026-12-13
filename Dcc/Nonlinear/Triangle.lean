import Dcc.Ast
import Dcc.Ast.Points
import Dcc.Relation
import Dcc.Nonlinear.Red
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.CasesM
import Lean.Elab.Tactic.ElabTerm
import Lean.LocalContext
import Lean.Elab.Tactic.Meta
import Init.Tactics
import Lean
import Lean.Parser.Tactic

namespace Expr

macro "cases_and_arity" tm:Lean.Parser.Tactic.elimTarget : tactic =>
  `(tactic| (cases $tm; try (any_goals (cases_arity)); expose_names))

theorem lem_set_points₂_point_ar (heq : point_arity A = n) {l : Array Expr} (heq₂ : l.size = A.point_arity) : n = (A.set_points ⟨l, heq₂⟩).point_arity := by
  cases A
  <;> grind

theorem set_points_twice (heq : point_arity A = n) {l₁ l₂ : Array Expr} (heq₂ : l₁.size = n) (heq₃ : l₂.size = n) : (set_points A ⟨l₁, heq₂ ▸ heq.symm⟩).set_points ⟨l₂, by simp [← lem_set_points₂_point_ar heq (heq.symm ▸ heq₂), heq₃]⟩ = A.set_points ⟨l₂, (heq₃ ▸ heq.symm)⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points])

theorem lem_get_points₁ (heq : point_arity A = 1) : x' = (A.set_points ⟨#[x'], heq ▸ rfl⟩).points.get ⟨0, by simp [← lem_set_points₂_point_ar heq (l := #[x']) (heq ▸ rfl)]⟩ := by
  cases A
  any_goals (grind [point_arity])
  any_goals (simp [set_points, points]; rfl)

theorem lem_set_points₂_eq {A : Expr} (heq : point_arity A = 2) : ((A.set_points ⟨#[x', y'], by simp_all⟩).set_points ⟨#[x'_1, y'_1], lem_set_points₂_point_ar (heq ▸ rfl) (heq ▸ rfl)⟩) = A.set_points ⟨#[x'_1, y'_1], by simp_all⟩ := by
  cases A
  <;> grind

theorem lem_set_points₃_eq {A : Expr} (heq : point_arity A = 3) : ((A.set_points ⟨#[x', y', z'], by simp_all⟩).set_points ⟨#[x'_1, y'_1, z'_1], lem_set_points₂_point_ar (heq ▸ rfl) (heq ▸ rfl)⟩) = A.set_points ⟨#[x'_1, y'_1, z'_1], by simp_all⟩ := by
  cases A
  <;> grind

theorem lem_get_points₂₁ {A : Expr} (heq : point_arity A = 2) : x' = (A.set_points ⟨#[x', y'], heq ▸ rfl⟩).points.get ⟨0, by rw [← lem_set_points₂_point_ar heq (heq ▸ rfl)]; simp⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

theorem lem_get_points₂₂ {A : Expr} (heq : point_arity A = 2) : y' = (A.set_points ⟨#[x', y'], heq ▸ rfl⟩).points.get ⟨1, by rw [← lem_set_points₂_point_ar heq (heq ▸ rfl)]; simp⟩ := by
  cases A
  any_goals (cases_arity)
  any_goals (simp [set_points, points]; rfl)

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

open Lean Parser.Tactic in
syntax "cases_lit_size" "[" elimTarget,* "]" : tactic
syntax "cases_lit_size" "*" : tactic
syntax "do_matching" tacticSeq "on" term : tactic

open Lean Parser.Tactic in
macro_rules
  | `(tactic| cases_lit_size [$x:elimTarget,*]) => do
    let tacs : Array (Lean.TSyntax `tactic) := ((← x.getElems.toList.mapM
      (fun x => `(tactic| cases $x:elimTarget))) ++ [(← `(tactic| ((try simp [points, Vector.get, literal_size]); (try omega))))]).toArray
    `(tactic| ($[$tacs:tactic]*))
  | `(tactic| cases_lit_size *) => do
    `(tactic| (
      try (casesm* _ = _)
      (try simp [points, Vector.get, literal_size]); (try omega)))

theorem point_literal_size_lt (n : ℕ) (hlt : n < point_arity e := by cases_lit_size *) : literal_size (e.points.get ⟨n, hlt⟩) < literal_size e := by
  cases e
  any_goals (
    dsimp [point_arity] at hlt
    interval_cases n
    any_goals (
      simp [points, Vector.get, literal_size]
      try omega))
  any_goals (grind [point_arity])

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
elab "do_matching" tacs:tacticSeq "on" pats:term,* "with" assign:ident : tactic => do
  let pats ← elabPatterns pats
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let assign := assign.getId.eraseMacroScopes
    let matching_tms : Array (FVarId × Lean.Name × Lean.Expr) ← Lean.Meta.liftMetaM (lctx.decls.toArray.filterMapM (fun (h : Option LocalDecl) => do
      let some h ← (pure h) | return none
      if h.isImplementationDetail then return none
      if ← matchPatterns pats h.type then
        return .some (h.fvarId, h.userName, h.type)
      else return .none))
    let hyps : Array Meta.Hypothesis ← (matching_tms.zip (List.range matching_tms.toList.length).toArray).mapM (fun (⟨fid, _uname, ty⟩, i) => do
      pure ⟨(Lean.Name.str assign s!"x{i}"), ty, .fvar fid, .default, .default⟩)
    let ⟨_, g'⟩ ← g.assertHypotheses hyps
    replaceMainGoal [g']
    evalTactic tacs

def Devel.literal_size (A x x' : Expr) (_h : Devel x x') (hlt : x.literal_size < A.literal_size := by cases_lit_size *) : x.literal_size < A.literal_size := hlt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000000 in
theorem ParRed.triangle (hr : A ⇒ᵦ B) (h_devel : Devel A A') : B ⇒ᵦ A' := by
  match heq : hr with
  | .point₁ heq hr₁ =>
    cases h_devel
    case point₂ | point₃ =>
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
      have h := ParRed.point₁ (e := (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩)) (heq.trans heq_1) (ParRed.triangle (heq₂ ▸ hr₁) (by assumption))
      have heq₃ : ((A.set_points ⟨#[x'], heq_1 ▸ rfl⟩).set_points ⟨#[x'_1], (heq.trans heq_1).symm⟩) = A.set_points ⟨#[x'_1], heq_1.symm⟩ :=
        set_points_twice heq_1 rfl rfl
      exact (heq₃ ▸ h)
    any_goals (cases_arity)
  | .point₂ heq hr₁ hr₂ =>
    cases h_devel
    case point₁ | point₃ =>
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
      have h := ParRed.point₂ (e := (A.set_points ⟨#[x', y'], by simp [heq_1]⟩)) (by simp [heq, heq_1])
        (ParRed.triangle (heq₂ ▸ hr₁) (by assumption))
        (ParRed.triangle (heq₃ ▸ hr₂) (by assumption))
      have heq₅ : ((A.set_points ⟨#[x', y'], by simp [heq_1]⟩).set_points ⟨#[x'_1, y'_1], by simp [heq, heq_1]⟩) = A.set_points ⟨#[x'_1, y'_1], by simp [heq_1]⟩ := lem_set_points₂_eq heq_1
      exact (heq₅ ▸ h)
    any_goals (cases_arity)
  | .point₃ heq hr₁ hr₂ hr₃ =>
    cases h_devel
    case point₁ | point₂ =>
      expose_names
      cases heq_1.symm.trans heq_2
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
        (ParRed.triangle (heq₂ ▸ hr₁) (by assumption))
        (ParRed.triangle (heq₃ ▸ hr₂) (by assumption))
        (ParRed.triangle (heq₄ ▸ hr₃) (by assumption))
      have heq₅ : ((A.set_points ⟨#[x', y', z'], heq_1 ▸ rfl⟩).set_points ⟨#[x'_1, y'_1, z'_1], by rw [heq, heq_1]; rfl⟩) = A.set_points ⟨#[x'_1, y'_1, z'_1], by rw [heq_1]; rfl⟩ := lem_set_points₃_eq (by assumption)
      exact (heq₅ ▸ h)
    any_goals (cases_arity)
  | .refl_sort | .refl_top  | .refl_bot  | .refl_tintro
  | .refl_hole | .refl_bool | .refl_true | .refl_false
  | .refl_subst =>
    expose_names
    cases h; cases h_1
    cases h_devel
    case point₁ heq _ | point₂ heq _ | point₃ heq _ =>
      cases_arity
    any_goals (constructor)
  | .congr hr₁ hr₂ =>
    expose_names
    have hlt : literal_size A < 1 + literal_size f + literal_size x := by
      cases_lit_size [h, h_1]
    cases heq₃ : h_devel
    case id =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · have hlt₁ : literal_size x < literal_size A := by
          cases_lit_size [h]
        constructor
        any_goals (exact ParRed.triangle (by assumption) (by assumption))
    case fstc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : literal_size a < literal_size A := by
            cases_lit_size [h]
          apply ParRed.fstc
          expose_names
          any_goals (exact ParRed.triangle (by assumption) (by assumption))
    case sndc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : literal_size b < literal_size A := by
            cases_lit_size [h]
          apply ParRed.sndc
          expose_names
          any_goals (exact ParRed.triangle (by assumption) (by assumption))
    case pair =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · constructor
        · expose_names
          have hlt : 1 + literal_size ((β.pair M N).points.get ⟨0, by simp [point_arity]⟩) + literal_size x < literal_size A := by
            cases_lit_size [h]
          have hlt₁ : literal_size (((β.pair M N).points.get ⟨0, by simp [point_arity]⟩).app x) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₂ : literal_size (((β.pair M N).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₃ : literal_size (((β.pair M N).points.get ⟨2, by simp [point_arity]⟩).app x) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
    case eql =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases h_4
        any_goals (cases_arity)
        expose_names
        have hlt₁ : (B_1.app x_1).literal_size < A.literal_size := by
          cases_lit_size [h]
        have hlt₂ : x.literal_size < A.literal_size := by
          cases_lit_size [h]
        constructor
        · exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
        · exact ParRed.triangle (by assumption) (by assumption)
    case evalc =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases hr₂
        any_goals (cases_arity)
        · have hlt₁ : (x.app y).literal_size < A.literal_size := by
            cases_lit_size [h]
          have hlt₂ : z.literal_size < A.literal_size := by
            cases_lit_size [h]
          constructor
          · exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
          · exact ParRed.triangle (by assumption) (by assumption)
    case eq_mk =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      · expose_names
        cases h_5
        any_goals (cases_arity)
        expose_names
        cases h_5
        any_goals (cases_arity)
        constructor
        · have hlt : literal_size ((B_1.eq_mk.points.get ⟨0, by simp [point_arity]⟩).app x_1) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt : literal_size y < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (by assumption) (by assumption)
        · have hlt : literal_size x < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (by assumption) (by assumption)
    case quot =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((β.quot x_1).points.get ⟨1, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (by assumption) (by assumption)
    case ind_w =>
      cases_and_arity hr₁
      iterate 2 (cases_and_arity h_7)
      cases_and_arity hr₂
      iterate 3 (cases_and_arity h_12)
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)
        try (have hlt₅ := Devel.literal_size A _ _ hdev.x4)) on (Devel _ _) with hdev
      have ha := ParRed.triangle (by assumption) h_2
      have hb := ParRed.triangle (by assumption) h_3
      have hc := ParRed.triangle (by assumption) h_4
      have hd := ParRed.triangle (by assumption) h_5
      have he := ParRed.triangle (.point₃ (by simp [point_arity]) (by assumption) (by assumption) (by assumption)) h_6
      apply ParRed.ind_w
      <;> assumption
    case ind_eq =>
      cases_and_arity hr₁
      iterate 3 (
        expose_names
        cases h_6
        any_goals (cases_arity))
      cases_and_arity hr₂
      iterate 2 (
        expose_names
        cases h_12
        any_goals (cases_arity))
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)) on (Devel _ _) with hdev
      have ha := ParRed.triangle (by assumption) h_2
      have hb := ParRed.triangle (by assumption) h_3
      have hc := ParRed.triangle (by assumption) h_4
      have hd := ParRed.triangle (.congr (.congr (.point₁ rfl (by assumption)) (by assumption)) (by assumption)) h_5
      apply ParRed.ind_eq
      <;> assumption
    case ind_bool_false | ind_bool_true =>
      cases hr₁
      any_goals (cases_arity)
      expose_names
      cases h_3
      any_goals (cases_arity)
      cases hr₂
      any_goals (cases_arity)
      · constructor
        · have hlt₁ : literal_size (((motive.ind_bool x y).points.get ⟨2, by simp [point_arity]⟩).app env) < literal_size A := by
            cases_lit_size [h]
          have hlt₂ : literal_size (((motive.ind_bool x y).points.get ⟨1, by simp [point_arity]⟩).app env) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
    case comp =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((x_1.comp y).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size ((x_1.comp y).points.get ⟨0, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (by assumption) (by assumption)
    case curr =>
      cases hr₁
      any_goals (cases_arity)
      expose_names
      cases h_4
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((α.curr β x_1).points.get ⟨2, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (by assumption) (by assumption)
      · expose_names
        have hlt : literal_size (β.mkc y x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (.point₃ (e := (β.mkc y x)) rfl (by assumption) (by assumption) (by assumption)) (by assumption)
    case sigma =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨0, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.triangle (.congr (by assumption) (by assumption)) (by assumption)
    case congr =>
      expose_names
      constructor
      · have hlt : literal_size f < literal_size (f.app x) := by
          have x_pos := literal_size_pos (e := x)
          match heq : literal_size x with
          | .zero
          | .succ n => grind
        exact ParRed.triangle (by assumption) (by assumption)
      · have hlt : literal_size x < literal_size (f.app x) := by
          have f_pos := literal_size_pos (e := f)
          match heq : literal_size f with
          | .zero
          | .succ n => grind
        exact ParRed.triangle (by assumption) (by assumption)
    case point₁ | point₂ | point₃ => grind [point_arity]
  | .ind_w hr₁ hr₂ hr₃ hr₄ hr₅ =>
    cases h_devel
    case ind_w =>
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)
        try (have hlt₅ := Devel.literal_size A _ _ hdev.x4)
        try (have hlt₆ := Devel.literal_size A _ _ hdev.x5)) on (Devel _ _) with hdev
      constructor
      · constructor
        · constructor
          · expose_names
            exact ParRed.triangle (by assumption) (by assumption)
          · expose_names
            exact ParRed.triangle (by assumption) (by assumption)
        · expose_names
          exact ParRed.triangle (by assumption) (by assumption)
      · constructor
        · constructor
          · constructor
            · expose_names
              exact ParRed.triangle (by assumption) (by assumption)
            · expose_names
              exact ParRed.triangle (by assumption) (by assumption)
          · expose_names
            exact ParRed.triangle (by assumption) (by assumption)
        · expose_names
          exact ParRed.triangle (by assumption) (by assumption)
        · rfl
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
  | .comp hr₁ hr₂  | .eq_mk hr₁ hr₂ hr₃
  | .curr hr₁ hr₂  | .sigma hr₁ hr₂
  | .evalc hr₁ hr₂ | .eql hr₁ hr₂ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      expose_names
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)) on (Devel _ _) with hdev
      constructor
      any_goals (exact ParRed.triangle (by assumption) (by assumption))
      try (rfl)
  | .ind_eq hr₁ hr₂ hr₃ hr₄ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      expose_names
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)
        try (have hlt₅ := Devel.literal_size A _ _ hdev.x4)) on (Devel _ _) with hdev
      have ha := ParRed.triangle (by assumption) h_2
      have hb := ParRed.triangle (by assumption) h_3
      have hc := ParRed.triangle (by assumption) h_4
      have hd := ParRed.triangle (by assumption) h_5
      constructor
      · constructor
        · constructor
          <;> assumption
        · assumption
      · assumption
  | .fstc hr₁ | .sndc hr₁ | .quot hr₁ | .id hr₁ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      do_matching (have hlt₁ := Devel.literal_size A _ _ hdev.x0) on (Devel _ _) with hdev
      exact hr₁.triangle (by assumption)
  | .ind_bool_true hr₁ | .ind_bool_false hr₁ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      do_matching (have hlt₁ := Devel.literal_size A _ _ hdev.x0) on (Devel _ _) with hdev
      constructor
      · exact ParRed.triangle (by assumption) (by assumption)
      · exact .refl
  | .pair hr₁ hr₂ hr₃ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      do_matching (
        have hlt₁ := Devel.literal_size A _ _ hdev.x0
        have hlt₂ := Devel.literal_size A _ _ hdev.x1
        try (have hlt₃ := Devel.literal_size A _ _ hdev.x2)
        try (have hlt₄ := Devel.literal_size A _ _ hdev.x3)
        try (have hlt₅ := Devel.literal_size A _ _ hdev.x4)) on (Devel _ _) with hdev
      constructor
      any_goals (exact ParRed.triangle (by assumption) (by assumption))
      · apply ParRed.congr
        <;> (exact ParRed.triangle (by assumption) (by assumption))
      rfl
termination_by (literal_size A, literal_size B)

#check ParRed.triangle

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
  | (DCC ((=.Rec B C case_refl) env x x₂ ((Refl B₂) env₂ x₃))) =>
    .some (by constructor)
  | _ => .none

def IsRedex.complete (h : IsRedex e) : is_redex e = .some h := by
  cases h
  <;> (simp [is_redex])

declare_syntax_cat tgt

syntax "with" "[" Lean.Parser.Tactic.elimTarget,* "]" : tgt

macro "vars_decreasing" "[" tm:term,* "]" "in" in_e:term hwith:(tgt)? : tactic => do
  let nms := (List.range tm.getElems.size).map (fun x => (Lean.mkIdent (Lean.Name.str .anonymous s!"x.{x}").eraseMacroScopes))
  let tacs : Array (Lean.TSyntax `tactic) ← (tm.getElems.zip nms.toArray).mapM (fun (idt, h) => do
    match hwith with
    | .some x =>
      match x with
      | `(tgt| with [$tgts,*]) =>
        let lems : Lean.Syntax.TSepArray `Lean.Parser.Tactic.simpLemma "," := Lean.Syntax.TSepArray.mk <| ← tgts.getElems.mapM (fun (x : Lean.TSyntax `Lean.Parser.Tactic.elimTarget) => `(Lean.Parser.Tactic.simpLemma| $(⟨x⟩)))
        `(tactic| (
          try (let $h : Expr.literal_size $idt < Expr.literal_size $in_e := by cases_lit_size [$tgts,*])
          try (have $h := point_literal_size_lt (n := $idt) (e := $in_e) (hlt := by first | (simp [$lems,*]; try grind) | cases_lit_size [$tgts,*]))))
      | x => Lean.Macro.throwErrorAt x "unsupported"
    | .none => `(tactic| (
      try (let $h : Expr.literal_size $idt < Expr.literal_size $in_e := by cases_lit_size *)
      try (have $h := point_literal_size_lt (n := $idt) (e := $in_e) (hlt := by cases_lit_size *)))))
  `(tactic| ($[$tacs:tactic]*))

open Dsl in
inductive ViewNoPoints : Expr → Type
  | hole   : ViewNoPoints (DCC (hole _n))
  | subst  : ViewNoPoints (DCC (Subst _A _x))
  | sort   : ViewNoPoints (DCC (Sort u))
  | top    : ViewNoPoints (DCC 𝟙)
  | bot    : ViewNoPoints (DCC 𝟘)
  | tintro : ViewNoPoints (DCC ∗)
  | bool   : ViewNoPoints (DCC 𝟚)
  | true   : ViewNoPoints (DCC 𝟙₂)
  | false  : ViewNoPoints (DCC 𝟘₂)
  | app    : ViewNoPoints (DCC (f x))

def view_no_points (e : Expr) (heq : point_arity e = 0) : ViewNoPoints e := by
  cases e
  any_goals cases_arity
  any_goals (constructor)

def ViewNoPoints.complete (h : ViewNoPoints e) : view_no_points e heq = h := by
  cases h
  <;> simp [view_no_points]

set_option maxHeartbeats 200000000 in
def devel (e : Expr) : Σ' (e' : Expr), Devel e e' :=
  open Dsl in match e.cases_point_arity' with
  | .inl ⟨heq⟩ =>
    match e, view_no_points e heq with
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
      match heq : is_redex (DCC (f x)) with
      | .some h_redex =>
        match heq : (DCC (f x)), h_redex with
        | (DCC ((W.Rec B C motive) x₀ e₀ ((W.Sup B₂ C₂) x₂ y f₀))), .ind_w =>
          vars_decreasing [f, e₀, y, f₀, x₂, (DCC (W.Rec B C motive))] in (DCC (f x)) with [heq]
          exact ⟨_, .ind_w (devel _).2 (devel _).2 (devel _).2 (devel _).2 (devel _).2⟩
        | (DCC ((=.Rec B C case_refl) env x₀ x₂ ((Refl B₂) env₂ x₃))), .ind_eq =>
          vars_decreasing [case_refl, env, x₀, (DCC ((Refl B₂) env₂ x₃))] in (DCC (f x)) with [heq]
          exact ⟨_, .ind_eq (devel _).2 (devel _).2 (devel _).2 (devel _).2⟩
        | (DCC? ((⟨,⟩β M N) x₀)), .pair =>
          vars_decreasing [(DCC (β x₀)), (DCC (M x₀)), (DCC (N x₀))] in (DCC (f x)) with [heq]
          exact ⟨_, .pair (devel _).2 (devel _).2 (devel _).2⟩
        | (DCC ((Eql B) x₀ y)), .eql =>
          vars_decreasing [(DCC (B x₀)), y] in (DCC (f x)) with [heq]
          exact ⟨_, .eql (devel _).2 (devel _).2⟩
        | (DCC ((=' B) x₀ y z)), .eq_mk =>
          vars_decreasing [(DCC (B x₀)), y, z] in (DCC (f x)) with [heq]
          exact ⟨_, .eq_mk (devel _).2 (devel _).2 (devel _).2⟩
        | (DCC? ((Eval _α _β x₀) (,__β y z))), .evalc =>
          vars_decreasing [(DCC (x₀ y)), z] in (DCC (f x)) with [heq]
          exact ⟨_, .evalc (devel _).2 (devel _).2⟩
        | (DCC? ((𝟚.Rec motive x₀ y) env 𝟙₂)), .ind_bool_true =>
          vars_decreasing [(DCC (x₀ env))] in (DCC (f x)) with [heq]
          exact ⟨_, .ind_bool_true (devel _).2⟩
        | (DCC? ((𝟚.Rec motive x₀ y) env 𝟘₂)), .ind_bool_false =>
          vars_decreasing [(DCC (y env))] in (DCC (f x)) with [heq]
          exact ⟨_, .ind_bool_false (devel _).2⟩
        | (DCC? ((`β x₀) y)), .quot =>
          vars_decreasing [x₀] in (DCC (f x)) with [heq]
          exact ⟨_, .quot (devel _).2⟩
        | (DCC? ((Id α) x₀)), .id =>
          vars_decreasing [x₀] in (DCC (f x)) with [heq]
          exact ⟨_, .id (devel _).2⟩
        | (DCC? ((Fst _β) (,β a b))), .fstc =>
          vars_decreasing [a] in (DCC (f x)) with [heq]
          exact ⟨_, .fstc (devel _).2⟩
        | (DCC? ((Snd _β) (,β a b))), .sndc =>
          vars_decreasing [b] in (DCC (f x)) with [heq]
          exact ⟨_, .sndc (devel _).2⟩
        | (DCC? ((∘ x₀ y) z)), .comp =>
          vars_decreasing [(DCC (y z)), x₀] in (DCC (f x)) with [heq]
          exact ⟨_, .comp (devel _).2 (devel _).2⟩
        | (DCC? ((Λ α β x₀) y z)), .curr =>
          vars_decreasing [x₀, (DCC (,β y z))] in (DCC (f x)) with [heq]
          exact ⟨_, .curr (devel _).2 (devel _).2⟩
        | (DCC? ((Σ' B C) x₀)), .sigma =>
          vars_decreasing [DCC (B x₀), DCC (C x₀)] in (DCC (f x)) with [heq]
          exact ⟨_, .sigma (devel _).2 (devel _).2⟩
      | .none =>
        have hlt₁ : literal_size f < literal_size (DCC (f x)) := by
          have x_pos := literal_size_pos (e := x)
          match heq_x : literal_size x with
          | .zero | .succ _n => grind
        have hlt₂ : literal_size x < literal_size (DCC (f x)) := by
          have f_pos := literal_size_pos (e := f)
          match heq_f : literal_size f with
          | .zero | .succ _n => grind
        have hn : IsRedex (DCC (f x)) → False := fun h => by simp_all [h.complete]
        exact ⟨_, .congr hn (devel _).2 (devel _).2⟩
  | .inr (.inl ⟨heq⟩) => by
    vars_decreasing [0] in e
    exact ⟨_, .point₁ heq (devel _).2⟩
  | .inr (.inr (.inl ⟨heq⟩)) => by
    vars_decreasing [0, 1] in e
    exact ⟨_, .point₂ heq (devel _).2 (devel _).2⟩
  | .inr (.inr (.inr (.inl ⟨heq⟩))) => by
    vars_decreasing [0, 1, 2] in e
    exact ⟨_, .point₃ heq (devel _).2 (devel _).2 (devel _).2⟩
  | .inr (.inr (.inr (.inr ⟨heq⟩))) => by
    cases e
    <;> cases_arity
termination_by literal_size e

#check devel

theorem cases_point_eq₁ (heq : point_arity e = 1) : cases_point_arity' e = .inr (.inl ⟨heq⟩) := by
  cases e
  any_goals (cases_arity)
  any_goals (simp [cases_point_arity', point_arity])

theorem cases_point_eq₂ (heq : point_arity e = 2) : cases_point_arity' e = .inr (.inr (.inl ⟨heq⟩)) := by
  cases e
  any_goals (cases_arity)
  any_goals (simp [cases_point_arity', point_arity])

theorem cases_point_eq₃ (heq : point_arity e = 3) : cases_point_arity' e = .inr (.inr (.inr (.inl ⟨heq⟩))) := by
  cases e
  any_goals (cases_arity)
  any_goals (simp [cases_point_arity', point_arity])

theorem cases_point_eq₄ (heq : point_arity e = 4) : cases_point_arity' e = .inr (.inr (.inr (.inr ⟨heq⟩))) := by
  cases e
  any_goals (cases_arity)

set_option maxHeartbeats 200000000 in
theorem Devel.complete (h : Devel A B) : devel A =  ⟨B, h⟩ := by
  induction h
  case congr =>
    expose_names
    unfold devel
    dsimp [cases_point_arity', point_arity, view_no_points]
    have heq : is_redex (DCC (f x)) = .none := by
      apply Option.eq_none_iff_forall_ne_some.mpr
      intro hh
      exact (h hh).elim
    simp
    split
    case h_1 heq' =>
      cases heq'.symm.trans heq
    · grind
  case ind_w | pair | ind_eq | eql | eq_mk | evalc | ind_bool_true | ind_bool_false
  | quot | id | fstc | sndc | comp | curr | sigma =>
    expose_names
    unfold devel
    dsimp [cases_point_arity', point_arity, view_no_points]
    simp [is_redex]
    grind
  case point₁ =>
    expose_names
    unfold devel
    have heq : cases_point_arity' e = (.inr (.inl ⟨heq⟩)) := cases_point_eq₁ heq
    rw [heq]
    simp
    grind
  case point₂ =>
    expose_names
    unfold devel
    have heq : cases_point_arity' e = (.inr (.inr (.inl ⟨heq⟩))) := cases_point_eq₂ heq
    rw [heq]
    simp
    grind
  case point₃ =>
    expose_names
    unfold devel
    have heq : cases_point_arity' e = (.inr (.inr (.inr (.inl ⟨heq⟩)))) := cases_point_eq₃ heq
    rw [heq]
    simp
    grind
  any_goals (
    unfold devel
    rfl)

#check Devel.complete

instance : Decidable (Devel A B) :=
  if heq : (devel A).fst = B then
    .isTrue (heq ▸ (devel A).snd)
  else
    .isFalse (fun hh => by
      have heq' := hh.complete
      simp [heq'] at heq)

end Expr
