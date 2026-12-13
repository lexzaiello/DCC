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

theorem point_literal_size_lt (n : ℕ) (hlt : n < point_arity e) : literal_size (e.points.get ⟨n, hlt⟩) < literal_size e := by
  cases e
  any_goals (
    dsimp [point_arity] at hlt
    interval_cases n
    any_goals (
      simp [points, Vector.get, literal_size]
      try omega))
  any_goals (grind [point_arity])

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

set_option profiler true in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000000 in
theorem ParRed.diamond (hr : A ⇒ᵦ B) (h_devel : Devel A A') : B ⇒ᵦ A' := by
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
      have h := ParRed.point₁ (e := (A.set_points ⟨#[x'], heq_1 ▸ rfl⟩)) (heq.trans heq_1) (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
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
        (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
        (ParRed.diamond (heq₃ ▸ hr₂) (by assumption))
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
        (ParRed.diamond (heq₂ ▸ hr₁) (by assumption))
        (ParRed.diamond (heq₃ ▸ hr₂) (by assumption))
        (ParRed.diamond (heq₄ ▸ hr₃) (by assumption))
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
        any_goals (exact ParRed.diamond (by assumption) (by assumption))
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
          any_goals (exact ParRed.diamond (by assumption) (by assumption))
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
          any_goals (exact ParRed.diamond (by assumption) (by assumption))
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
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₂ : literal_size (((β.pair M N).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt₃ : literal_size (((β.pair M N).points.get ⟨2, by simp [point_arity]⟩).app x) < literal_size A := by
            cases_lit_size [h]
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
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
        · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · exact ParRed.diamond (by assumption) (by assumption)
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
          · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
          · exact ParRed.diamond (by assumption) (by assumption)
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
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
        · have hlt : literal_size y < literal_size A := by
            cases_lit_size [h]
          exact ParRed.diamond (by assumption) (by assumption)
        · have hlt : literal_size x < literal_size A := by
            cases_lit_size [h]
          exact ParRed.diamond (by assumption) (by assumption)
    case quot =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((β.quot x_1).points.get ⟨1, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (by assumption) (by assumption)
    case ind_w =>
      cases_and_arity hr₁
      iterate 2 (cases_and_arity h_7)
      cases_and_arity hr₂
      iterate 3 (cases_and_arity h_12)
      have hlt : literal_size e < literal_size A := by
        cases_lit_size [h]
      have hlt₂ : literal_size y < literal_size A := by
        cases_lit_size [h]
      have hlt₃ : literal_size f < literal_size A := by
        cases_lit_size [h]
      have hlt₄ : literal_size x < literal_size A := by
        cases_lit_size [h]
      have hlt₅ : literal_size (B_1.ind_w C motive) < literal_size A := by
        cases_lit_size [h]
      have ha := ParRed.diamond (by assumption) h_2
      have hb := ParRed.diamond (by assumption) h_3
      have hc := ParRed.diamond (by assumption) h_4
      have hd := ParRed.diamond (by assumption) h_5
      have he := ParRed.diamond (.point₃ (by simp [point_arity]) (by assumption) (by assumption) (by assumption)) h_6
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
      have hlt₁ : literal_size case_refl < literal_size A := by
        cases_lit_size [h]
      have hlt₂ : literal_size env < literal_size A := by
        cases_lit_size [h]
      have hlt₃ : literal_size x < literal_size A := by
        cases_lit_size [h]
      have hlt₄ : literal_size ((B₂.refl.app env₂).app x₃) < literal_size A := by
        cases_lit_size [h]
      have ha := ParRed.diamond (by assumption) h_2
      have hb := ParRed.diamond (by assumption) h_3
      have hc := ParRed.diamond (by assumption) h_4
      have hd := ParRed.diamond (.congr (.congr (.point₁ rfl (by assumption)) (by assumption)) (by assumption)) h_5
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
          exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    case comp =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((x_1.comp y).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size ((x_1.comp y).points.get ⟨0, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (by assumption) (by assumption)
    case curr =>
      cases hr₁
      any_goals (cases_arity)
      expose_names
      cases h_4
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size ((α.curr β x_1).points.get ⟨2, by simp [point_arity]⟩) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (by assumption) (by assumption)
      · expose_names
        have hlt : literal_size (β.mkc y x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (.point₃ (e := (β.mkc y x)) rfl (by assumption) (by assumption) (by assumption)) (by assumption)
    case sigma =>
      expose_names
      cases hr₁
      any_goals (cases_arity)
      constructor
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨0, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · have hlt : literal_size (((B_1.sigma' C).points.get ⟨1, by simp [point_arity]⟩).app x) < literal_size A := by
          cases_lit_size [h]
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
  | .ind_w hr₁ hr₂ hr₃ hr₄ hr₅ =>
    cases h_devel
    case ind_w =>
      constructor
      · constructor
        · constructor
          · expose_names
            have hlt : literal_size e < literal_size A := by
              cases h_3
              simp [literal_size]
              omega
            exact ParRed.diamond (by assumption) (by assumption)
          · expose_names
            have hlt : literal_size y < literal_size A := by
              cases h_3
              simp [literal_size]
              omega
            exact ParRed.diamond (by assumption) (by assumption)
        · expose_names
          have hlt : f.literal_size < A.literal_size := by
            cases_lit_size [h_3]
          exact ParRed.diamond (by assumption) (by assumption)
      · constructor
        · constructor
          · constructor
            · expose_names
              have hlt : (B_1.ind_w C motive).literal_size < A.literal_size := by
                cases_lit_size [h_3]
              exact ParRed.diamond (by assumption) (by assumption)
            · expose_names
              have hlt : x₂.literal_size < A.literal_size := by
                cases_lit_size [h_3]
              exact ParRed.diamond (by assumption) (by assumption)
          · expose_names
            have hlt : e.literal_size < A.literal_size := by
              cases_lit_size [h_3]
            exact ParRed.diamond (by assumption) (by assumption)
        · expose_names
          have hlt : f.literal_size < A.literal_size := by
            cases_lit_size [h_3]
          exact ParRed.diamond (by assumption) (by assumption)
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
      any_goals (exact ParRed.diamond (by assumption) (by assumption))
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
  | .fstc hr₁ | .sndc hr₁ | .quot hr₁ | .id hr₁ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      do_matching (have hlt₁ := Devel.literal_size A _ _ hdev.x0) on (Devel _ _) with hdev
      exact hr₁.diamond (by assumption)
  | .ind_bool_true hr₁ | .ind_bool_false hr₁ =>
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      do_matching (have hlt₁ := Devel.literal_size A _ _ hdev.x0) on (Devel _ _) with hdev
      constructor
      · exact ParRed.diamond (by assumption) (by assumption)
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
      any_goals (exact ParRed.diamond (by assumption) (by assumption))
      · apply ParRed.congr
        <;> (exact ParRed.diamond (by assumption) (by assumption))
      rfl
termination_by (literal_size A, literal_size B)

#check ParRed.diamond

end Expr

