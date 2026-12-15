import Dcc.Ast
import Dcc.Ast.Points
import Mathlib.Tactic.IntervalCases

namespace Expr

open Lean.Meta in
open Lean in
def all_ldecls_with_type (ty : Lean.Expr) : MetaM (List FVarId) := do
  (← getLCtx).decls.toList.filterMapM (fun (decl : Option LocalDecl) => do
    let some decl ← (pure decl) | return none
    if decl.isImplementationDetail then return none
    if (← isDefEq ty decl.type) then
      return some decl.fvarId
    else
      return none)

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
elab "nth_assumption" n:num : tactic => do
  let n := n.getNat
  let g ← getMainGoal
  g.withContext do
    let decls ← all_ldecls_with_type (← g.getType)
    let some assump := ((List.head? >=> pure ∘ Lean.Expr.fvar) ∘ (· ++ decls) ∘ List.drop n) decls
      | return ()
    g.assign assump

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
  | DCC (∘ f g)  => (f.literal_size.succ * 2) + g.literal_size + 2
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
def find_matching_hyps (pats : Lean.Syntax.TSepArray `term ",") : Lean.Elab.Tactic.TacticM (Array LocalDecl) := do
  let pats ← elabPatterns pats
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    Lean.Meta.liftMetaM (lctx.decls.toArray.filterMapM (fun (h : Option LocalDecl) => do
      let some h ← (pure h) | return none
      if h.isImplementationDetail then return none
      if ← matchPatterns pats h.type then
        return .some h
      else return .none))

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
def intro_matching (pats : Lean.Syntax.TSepArray `term ",") (assign : Lean.TSyntax `ident) : Lean.Elab.Tactic.TacticM (Array Meta.Hypothesis) := do
  let g ← getMainGoal
  g.withContext do
    let assign := assign.getId.eraseMacroScopes
    let matching_tms : Array (FVarId × Lean.Name × Lean.Expr) := (← (find_matching_hyps pats)).map (fun h => ⟨h.fvarId, h.userName, h.type⟩)
    let hyps : Array Meta.Hypothesis ← (matching_tms.zip (List.range matching_tms.toList.length).toArray).mapM (fun (⟨fid, _uname, ty⟩, i) => do
      pure ⟨(Lean.Name.str assign s!"x{i}"), ty, .fvar fid, .default, .default⟩)
    let ⟨_, g'⟩ ← g.assertHypotheses hyps
    pure hyps <* replaceMainGoal [g']

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
elab "intro_matching" pats:term,* "with" assign:ident : tactic => do
  let _ ← intro_matching pats assign
  pure ()

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
elab "do_matching" tacs:tacticSeq "on" pats:term,* "with" assign:ident : tactic => do
  let _ ← intro_matching pats assign
  evalTactic tacs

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
          try (have $h : Expr.literal_size $idt < Expr.literal_size $in_e := by cases_lit_size [$tgts,*])
          try (have $h := point_literal_size_lt (n := $idt) (e := $in_e) (hlt := by first | (simp [$lems,*]; try grind) | cases_lit_size [$tgts,*]))))
      | x => Lean.Macro.throwErrorAt x "unsupported"
    | .none => `(tactic| (
      try (have $h : Expr.literal_size $idt < Expr.literal_size $in_e := by cases_lit_size *)
      try (have $h := point_literal_size_lt (n := $idt) (e := $in_e) (hlt := by cases_lit_size *)))))
  `(tactic| ($[$tacs:tactic]*))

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

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
def mk_termination_proofs (pats : Lean.Syntax.TSepArray `term ",") (using_tm : Lean.TSyntax `term) (ind_idx : Lean.TSyntax `term) : Lean.Elab.Tactic.TacticM Unit := do
  let idt ← `(ident| hdev)
  let hyps ← intro_matching pats idt
  let tacs : Array (Lean.TSyntax `tactic) ← hyps.mapM (fun (hyp : Meta.Hypothesis) =>
    `(tactic| try (have hlt := $using_tm $ind_idx _ _ $(Lean.mkIdent hyp.userName))))
  let seq : Lean.TSyntax `Lean.Parser.Tactic.tacticSeq ← `(tacticSeq| ($[$tacs:tactic]*))
  evalTactic seq

open Mathlib.Tactic in
open Lean.Elab.Tactic in
open Lean.Elab (runTactic) in
open Lean in
elab "assert_dec_vars" "on" pats:term,* "using" using_tm:term "at" idx:term : tactic =>
  mk_termination_proofs pats using_tm idx

theorem size_lt_congr_fun : literal_size f < literal_size (DCC (f x)) := by
  have h_pos := literal_size_pos (e := x)
  match heq : x.literal_size with
  | .succ m | .zero => simp_all [literal_size]

theorem size_lt_congr_arg : literal_size x < literal_size (DCC (f x)) := by
  have h_pos := literal_size_pos (e := f)
  match heq : f.literal_size with
  | .succ m | .zero => simp_all [literal_size]

theorem size_lt_point : literal_size ((Expr.points e).get ⟨n, hlt⟩) < literal_size e := by
  cases_and_arity e
  any_goals (
    dcc_simp at hlt
    try (
      first
      | (
        interval_cases n
        any_goals (grind [set_points, points, Vector.get]))
      | (cases hlt; any_goals (grind [set_points, points, Vector.get]))))

end Expr
