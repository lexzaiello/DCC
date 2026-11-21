import Dcc.Ast
import Dcc.Red.Size
import Dcc.Ast.Points
import Dcc.Red.RelationProp
import Mathlib.Tactic

namespace Expr

open Dsl

inductive RedEta : Expr → Expr → Prop
  | comp_pi   : RedEta (DCC (∘ (Π B C) x)) (DCC (Π (∘ B x) (∘ C x)))
  | idl       : RedEta (DCC (∘ (Id A) x)) x
  | eval_curr : RedEta (DCC (Eval A B (Λ A₂ B₂ x))) x
  | point     : (n : ℕ)
    → (h : n < point_arity e)
    → RedEta ((points e).get ⟨n, h⟩) p'
    → RedEta e (e.set_points ((points e).set n p'))
  | congrFun  : RedEta f f' → RedEta (DCC? (f x)) (DCC? (f' x))
  | congrArg  : RedEta x x' → RedEta (DCC? (f x)) (DCC? (f x'))

theorem RedEta.decreasing (h : RedEta A B) : B.size < A.size := by
  induction h
  any_goals (grind)
  case comp_pi =>
    simp [size]
    ring_nf
    grind
  case point =>
    expose_names
    have h := point_size_lt' (n := n) (h := h)
    have h' : p'.size < e.size := by grind
    have h := set_point_size_lt (by assumption) rfl (by assumption)
    simp_all

@[dcc_force_reduce, dcc_force_aff, aesop unsafe norm (rule_sets := [DccForceReduce])]
def step_eta_head? (e : Expr) : Option ((e' : Expr) × (PULift.{1, 0} (RedEta e e'))) :=
  match e with
  | (DCC (∘ (Π B C) x))
  | DCC (∘ (Id A) x)
  | DCC (Eval A B (Λ A₂ B₂ x)) => .some ⟨_, ⟨by constructor⟩⟩
  | _ => .none

@[dcc_force_reduce, dcc_force_aff, aesop unsafe norm (rule_sets := [DccForceReduce])]
def step_eta? (e : Expr) : Option ((e' : Expr) × (PULift.{1, 0} (RedEta e e'))) :=
  open Dsl in match step_eta_head? e with
  | .some h => .some h
  | .none =>
    match e.cases_point_arity' with
    | .inl ⟨heq⟩ =>
      match e with
      | DCC? (f x) =>
        match f.step_eta?, x.step_eta? with
        | .some ⟨f', ⟨h₁⟩⟩, _ => .some ⟨(DCC? (f' x)), ⟨.congrFun h₁⟩⟩
        | _, .some ⟨x', ⟨h₁⟩⟩ => .some ⟨(DCC? (f x')), ⟨.congrArg h₁⟩⟩
        | _, _ => .none
      | _ => .none
    | .inr (.inl ⟨heq⟩) =>
      match (e.points.get ⟨0, by simp [heq]⟩).step_eta? with
      | .some ⟨_, ⟨h₁⟩⟩ =>
        .some ⟨_, ⟨.point 0 (by simp [heq]) h₁⟩⟩
      | .none => .none
    | .inr (.inr (.inl ⟨heq⟩)) =>
      match (e.points.get ⟨0, by simp [heq]⟩).step_eta?, (e.points.get ⟨1, by simp [heq]⟩).step_eta? with
      | .some ⟨_, ⟨h₁⟩⟩, _ =>
        .some ⟨_, ⟨.point 0 (by simp [heq]) h₁⟩⟩
      | _, .some ⟨_, ⟨h₂⟩⟩ =>
        .some ⟨_, ⟨.point 1 (by simp [heq]) h₂⟩⟩
      | _, _ => .none
    | .inr (.inr (.inr (.inl ⟨heq⟩))) =>
      match (e.points.get ⟨0, by simp [heq]⟩).step_eta?, (e.points.get ⟨1, by simp [heq]⟩).step_eta? with
      | .some ⟨_, ⟨h₁⟩⟩, _ =>
        .some ⟨_, ⟨.point 0 (by simp [heq]) h₁⟩⟩
      | _, .some ⟨_, ⟨h₂⟩⟩ =>
        .some ⟨_, ⟨.point 1 (by simp [heq]) h₂⟩⟩
      | _, _ =>
        match (e.points.get ⟨2, by simp [heq]⟩).step_eta? with
        | .some ⟨_, ⟨h₃⟩⟩ =>
          .some ⟨_, ⟨.point 2 (by simp [heq]) h₃⟩⟩
        | .none => .none
    | .inr (.inr (.inr (.inr ⟨heq⟩))) =>
      match (e.points.get ⟨0, by simp [heq]⟩).step_eta?, (e.points.get ⟨1, by simp [heq]⟩).step_eta? with
      | .some ⟨_, ⟨h₁⟩⟩, _ =>
        .some ⟨_, ⟨.point 0 (by simp [heq]) h₁⟩⟩
      | _, .some ⟨_, ⟨h₂⟩⟩ =>
        .some ⟨_, ⟨.point 1 (by simp [heq]) h₂⟩⟩
      | _, _ =>
        match (e.points.get ⟨2, by simp [heq]⟩).step_eta?, (e.points.get ⟨3, by simp [heq]⟩).step_eta? with
        | .some ⟨_, ⟨h₃⟩⟩, _ =>
          .some ⟨_, ⟨.point 2 (by simp [heq]) h₃⟩⟩
        | _, .some ⟨_, ⟨h₄⟩⟩ =>
          .some ⟨_, ⟨.point 3 (by simp [heq]) h₄⟩⟩
        | _, _ => .none
termination_by (e.size, sizeOf e)
decreasing_by
  any_goals (grind)

set_option maxHeartbeats 10000000 in
@[dcc_force_reduce, dcc_force_aff]
instance RedEta.instRedRel : RedRel (α := Expr) RedEta size where
  run := step_eta?
  decreasing := RedEta.decreasing

theorem eta_congrFun' {f x f' : Expr} (hr : Relation.ReflTransGen RedEta f f') : Relation.ReflTransGen RedEta (DCC? (f x)) (DCC? (f' x)) := by
  match hr.cases_head with
  | .inl h =>
    cases h
    exact .refl
  | .inr ⟨_, h₁, h₂⟩ =>
    have h_dec := RedEta.instRedRel.decreasing h₁
    exact .trans (.single (.congrFun h₁)) (eta_congrFun' h₂)
termination_by size f

theorem eta_congrArg' {f x : Expr} (hr : Relation.ReflTransGen RedEta x x') : Relation.ReflTransGen RedEta (DCC? (f x)) (DCC? (f x')) := by
  match hr.cases_head with
  | .inl h =>
    cases h
    exact .refl
  | .inr ⟨_, h₁, h₂⟩ =>
    have h_dec := RedEta.instRedRel.decreasing h₁
    exact .trans (.single (.congrArg h₁)) (eta_congrArg' h₂)
termination_by size x

theorem point_eta_trans' (_hr : RedEta ((points e).get ⟨n, h⟩) p') (hr' : Relation.ReflTransGen RedEta p' w) : Relation.ReflTransGen RedEta ((points ((e.set_points ((points e).set n p')))).get ⟨n, by
  have h := congr_point_arr (e := e) (p := ⟨n, h⟩) (p' := p')
  grind⟩) w := by
  have h := get_set_point (e := e) (p := ⟨n, h⟩) (p' := p')
  simp [h]
  assumption

theorem eta_point' (hr : Relation.ReflTransGen RedEta ((points e).get ⟨n, h⟩) p') : Relation.ReflTransGen RedEta e (e.set_points ((points e).set n p')) :=
  match hr.cases_head with
  | .inl h => by
    cases h
    have heq := get_set_point (p := ⟨n, h⟩) (e := e) (p' := e.points.get ⟨n, h⟩)
    have heq' := get_set_point' (p := ⟨n, h⟩) (e := e) rfl
    simp [heq']
    exact Relation.ReflTransGen.refl
  | .inr ⟨_, h₁, h₂⟩ => by
    expose_names
    have h_dec := RedEta.instRedRel.decreasing h₁
    have h_dec₂ := decreasing? _ h₂
    have heq := set_same_point_comp (e := e) (x := w) (p := ⟨n, h⟩) (y := p')
    have hr' := RedEta.point _ _ h₁
    have hr'' := point_eta_trans' h₁ h₂
    have h_dec₃ := decreasing? _ hr''
    have h_dec₂ : (e.set_points (e.points.set n w h)).size < e.size := by
      have h_dec := RedEta.instRedRel.decreasing hr'
      grind
    have hrt' := eta_point' hr''
    have heq' := set_same_point_comp (e := e) (x := w) (p := ⟨n, h⟩) (y := p')
    simp [heq'] at hrt'
    exact Relation.ReflTransGen.trans (.single (.point n h h₁)) hrt'
termination_by e.size

set_option maxHeartbeats 100000000000 in
theorem eta_mk_point' {x y e : Expr} (hr : Relation.ReflTransGen RedEta x y) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflTransGen RedEta e (e.set_points ((points e).set n y)) := by
  match hr.cases_head with
  | .inl h =>
    cases h
    unfold point_arity at hn
    split at hn
    any_goals (grind)
  | .inr ⟨_, h₁, h₂⟩ =>
    cases heq
    have h_dec := RedEta.instRedRel.decreasing h₁
    have hr' := eta_point' hr
    exact hr'

theorem eta_mk_point'' {x y e : Expr} (n : ℕ) (hr : RedEta x y := by assumption) (hn : n < point_arity e := by point_arity) (heq : (points e)[(Fin.mk n hn)] = x := by first | rfl | grind | (dcc_simp; rfl)) : Relation.ReflTransGen RedEta e (e.set_points ((points e).set n y)) := eta_mk_point' (.single hr)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem RedEta.conf_point (h₁ : RedEta ((points e).get ⟨n, hn⟩) p') (h₂ : RedEta e C)
  (h : ∀ {C : Expr}, (e.points.get ⟨n, hn⟩).RedEta C → ∃ D, instRedRel.ReflTrans p' D ∧ instRedRel.ReflTrans C D) :
  ∃ D, RedEta.instRedRel.ReflTrans (e.set_points ((points e).set n p')) D ∧ RedEta.instRedRel.ReflTrans C D := by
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
          exact ⟨_, eta_mk_point' h₁ (n := 0), eta_mk_point' h₂ (n := 0)⟩)
  | .inr (.inr (.inl heq)) =>
    cases e
    any_goals (grind only [points, point_arity])
    case comp x y =>
      cases x
      case pi =>
        match n with
        | 0 =>
          match h₂ with
          | .comp_pi =>
            match h₁ with
            | .point 0 hn hr =>
              exact ⟨_, .single (by constructor), .single (.point 0 (by grind) (.point 0 (by point_arity) hr))⟩
            | .point 1 hn hr =>
              exact ⟨_, .single (by constructor), .single (.point 1 (by grind) (.point 0 (by point_arity) hr))⟩
          | .point 0 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 1 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
        | 1 =>
          match h₂ with
          | .comp_pi =>
            exact ⟨_, .single (by constructor), .trans (.single (.point 0 (by grind) (.point 1 (by point_arity) h₁)))
                                                       (.single (.point 1 (by grind) (.point 1 (by point_arity) h₁)))⟩
          | .point 1 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 0 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
      case id A =>
        match n with
        | 0 =>
          match h₂ with
          | .idl =>
            match h₁ with
            | .point 0 hn hr =>
              exact ⟨_, .single (by constructor), .refl⟩
          | .point 0 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 1 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 0 (by simp [point_arity]) h₁)⟩
        | 1 =>
          match h₂ with
          | .idl =>
            exact ⟨_, .single (by constructor), .single h₁⟩
          | .point 1 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 0 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩
      any_goals (
        match n with
        | 0 =>
          match h₂ with
          | .point 0 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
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
            refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 0 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 1 (by simp [point_arity]) h₁)⟩)
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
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
          refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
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
    case eval A B x =>
      cases x
      case curr A₂ B₂ x =>
        match n with
        | 0 =>
          match h₂ with
          | .point 0 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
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
          | .eval_curr =>
            exact ⟨_, .single (by constructor), .refl⟩
        | 1 =>
          match h₂ with
          | .point 1 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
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
          | .eval_curr =>
            exact ⟨_, .single (by constructor), .refl⟩
        | 2 =>
          match h₂ with
          | .point 2 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 2) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 2) (hn := ?_) (heq := ?_)⟩
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
            · simp [point_arity, set_points]
            · simp [set_points, points]; rfl
          | .point 0 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 0 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩
          | .point 1 hn hr =>
            simp [points, set_points]
            exact ⟨_, .single (.point 1 (by simp [point_arity]) hr), .single (.point 2 (by simp [point_arity]) h₁)⟩
          | .eval_curr =>
            match h₁ with
            | .point 0 hn hr | .point 1 hn hr =>
              exact ⟨_, .single (by constructor), .refl⟩
            | .point 2 hn hr =>
              exact ⟨_, .single (by constructor), .single hr⟩
      any_goals (
        match n with
        | 0 =>
          match h₂ with
          | .point 0 hn hr =>
            have ⟨_, h₁, h₂⟩ := h hr
            refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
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
            refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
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
            refine ⟨_, eta_mk_point' h₁ (n := 2) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 2) (hn := ?_) (heq := ?_)⟩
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
    any_goals (
      match n with
      | 0 =>
        match h₂ with
        | .point 0 hn hr =>
          have ⟨_, h₁, h₂⟩ := h hr
          refine ⟨_, eta_mk_point' h₁ (n := 0) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 0) (hn := ?_) (heq := ?_)⟩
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
          refine ⟨_, eta_mk_point' h₁ (n := 1) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 1) (hn := ?_) (heq := ?_)⟩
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
          refine ⟨_, eta_mk_point' h₁ (n := 2) (hn := ?_) (heq := ?_), eta_mk_point' h₂ (n := 2) (hn := ?_) (heq := ?_)⟩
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

theorem RedEta.conf (h₁ : RedEta A B) (h₂ : RedEta A C) : ∃ D, Relation.ReflTransGen RedEta B D ∧ Relation.ReflTransGen RedEta C D := by
  induction h₁ generalizing C
  · match h₂ with
    | .comp_pi => exact ⟨_, .refl, .refl⟩
    | (.point 0 hn (.point 0 hn' hr)) =>
      exact ⟨_, .single (.point 0 (by grind) (.point 0 (by point_arity) hr)), .single (by constructor)⟩
    | (.point 0 hn (.point 1 hn' hr)) =>
      exact ⟨_, .single (.point 1 (by grind) (.point 0 (by point_arity) hr)), .single (by constructor)⟩
    | (.point 1 hn hr) =>
      exact ⟨_, .trans (.single (.point 0 (by grind) (.point 1 (by point_arity) hr)))
                       (.single (.point 1 (by grind) (.point 1 (by point_arity) hr))),
                .single (by constructor)⟩
  · match h₂ with
    | .idl => exact ⟨_, .refl, .refl⟩
    | .point 0 hn (.point 0 hn₂ hr) =>
      exact ⟨_, .refl, .single (by constructor)⟩
    | .point 1 hn hr =>
      exact ⟨_, .single hr, .single (by constructor)⟩
  · match h₂ with
    | .eval_curr => exact ⟨_, .refl, .refl⟩
    | .point 0 hn hr
    | .point 1 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
    | .point 2 hn hr =>
      match hr with
      | .point 0 hn hr
      | .point 1 hn hr => exact ⟨_, .refl, .single (by constructor)⟩
      | .point 2 hn hr => exact ⟨_, .single hr, .single (by constructor)⟩
  case point => apply conf_point <;> assumption
  case congrFun =>
    cases h₂
    · grind
    · expose_names
      have ⟨D, h₁, h₂⟩ := a_ih h_1
      exact ⟨_, eta_congrFun' h₁, eta_congrFun' h₂⟩
    · expose_names
      exact ⟨_, .single (.congrArg h_1), .single (.congrFun h)⟩
  case congrArg =>
    cases h₂
    · grind
    · expose_names
      exact ⟨_, .single (.congrFun h_1), .single (.congrArg h)⟩
    · expose_names
      have ⟨D, h₁, h₂⟩ := a_ih h_1
      exact ⟨_, eta_congrArg' h₁, eta_congrArg' h₂⟩

@[dcc_rel, aesop norm (rule_sets := [DccRel])]
instance RedEta.instConf : Confluent RedEta := ⟨RedEta.conf⟩

@[dcc_rel, aesop norm (rule_sets := [DccRel])]
instance instConfRedEtaTrans : Confluent RedEta (m := Relation.ReflTransGen) := RedEta.instRedRel.globally_confluent

set_option maxHeartbeats 2000000 in
theorem RedEta.semi_complete {A B : Expr} (hr : A.RedEta B) : ∃ B', ∃ (h : A.RedEta B'), (step_eta? A) = .some ⟨B', ⟨h⟩⟩ := by
  unfold step_eta?
  split
  case h_1 heq =>
    unfold step_eta_head? at heq
    split at heq
    any_goals (grind)
  case h_2 heq_none =>
    split
    case h_1 =>
      split
      case h_1 =>
        cases hr
        case point => grind
        case congrFun hr =>
          have ⟨B', hr', heq'⟩ := semi_complete hr
          exact ⟨_, .congrFun hr', by simp [heq']⟩
        case congrArg hr =>
          split
          case h_1 hr' heq' => exact ⟨_, .congrFun hr', rfl⟩
          case h_2 hr' heq' hn =>
            exact ⟨_, .congrArg hr', by simp⟩
          case h_3 =>
            have ⟨B', hr', heq'⟩ := semi_complete hr
            grind
      case h_2 =>
        cases hr
        any_goals (grind)
    case h_2 =>
      cases hr
      any_goals (grind)
      case point hn hr =>
        expose_names
        rw [heq] at hn
        match n with
        | 0 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          exact ⟨_, .point 0 (by assumption) hr', by simp [heq']⟩
    case h_3 =>
      cases hr
      case idl | comp_pi => simp [step_eta_head?] at heq_none
      any_goals (grind)
      case point hn hr =>
        expose_names
        rw [heq] at hn
        match n with
        | 0 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          exact ⟨_, .point 0 (by assumption) hr', by simp [heq']⟩
        | 1 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 =>
            exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 =>
            exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          · aesop
    case h_4 =>
      cases hr
      any_goals (grind)
      case eval_curr => simp [step_eta_head?] at heq_none
      case point hn hr =>
        expose_names
        rw [heq] at hn
        match n with
        | 0 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          exact ⟨_, .point 0 (by assumption) hr', by simp [heq']⟩
        | 1 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 =>
            exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 =>
            exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          case h_3 hn₁ hn₂ =>
            simp_all
            grind
        | 2 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 => exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 => exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          case h_3 => exact ⟨_, .point 2 (by grind) (by assumption), by simp_all⟩
    case h_5 =>
      cases hr
      case point hn hr =>
        expose_names
        rw [heq] at hn
        match n with
        | 0 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          exact ⟨_, .point 0 (by assumption) hr', by simp [heq']⟩
        | 1 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 =>
            exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 =>
            exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          case h_3 hn₁ hn₂ =>
            simp_all
            grind
        | 2 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 => exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 => exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          case h_3 => exact ⟨_, .point 2 (by grind) (by assumption), by simp_all⟩
        | 3 =>
          have ⟨x', hr', heq'⟩ := semi_complete hr
          split
          case h_1 =>
            exact ⟨_, .point 0 (by grind) (by assumption), by simp_all⟩
          case h_2 =>
            exact ⟨_, .point 1 (by grind) (by assumption), by simp_all⟩
          case h_3 =>
            split
            case h_1 => exact ⟨_, .point 2 (by grind) (by assumption), by simp_all⟩
            case h_2 => exact ⟨_, .point 3 (by grind) (by assumption), by simp_all⟩
            case h_3 => simp_all; grind
      any_goals (
        focus
        try (
          dsimp [step_eta_head?] at heq_none
          cases heq_none)
        done)
      any_goals (
        focus
        try (
          expose_names
          simp [point_arity] at heq))
termination_by (A.size, sizeOf A)
decreasing_by
  any_goals (grind)

@[dcc_rel, aesop norm (rule_sets := [DccRel])]
instance RedEta.instSemicomplete : SemiComplete RedEta := ⟨RedEta.semi_complete⟩

@[dcc_rel, aesop norm (rule_sets := [DccRel])]
instance RedEta.instComplete : Complete (Relation.ReflTransGen RedEta) (P := IsNorm RedEta) := RedEta.instRedRel.instComplete

inductive RedEtaNorm : Expr → Expr → Type
  | mk : (hr : Relation.ReflTransGen RedEta A B) → (hn : IsNorm RedEta B) → RedEtaNorm A B
deriving Repr

@[aesop safe forward (rule_sets := [DccReduce]), dcc_rel]
def RedEtaNorm.complete {A B : Expr} (h : RedEtaNorm A B) : (reduce RedEta A).fst = B :=
  match h with
  | ⟨hr, hn⟩ => by
    have ha := reduce_complete_fst hr hn
    simp [ha]

@[aesop safe forward (rule_sets := [DccReduce]), dcc_rel]
def RedEtaNorm.complete_fst {A : Expr} (h : RedEtaNorm A B) : (reduce RedEta A).fst = B :=
  match h with
  | ⟨hr, hn⟩ => by
    have ha := reduce_complete_fst hr hn
    simp [ha]

@[aesop safe forward (rule_sets := [DccReduce]), dcc_rel]
def RedEtaNorm.complete_snd {A : Expr} (h : RedEtaNorm A B) : (reduce RedEta A).snd = ⟨reduce_sound rfl⟩ :=
  match h with
  | ⟨hr, hn⟩ => by simp

def RedEtaNorm.out_eq {A B : Expr} (h : RedEtaNorm A B) : B = (reduce RedEta A).fst :=
  match h with
  | .mk hr hn => by
    have heq := reduce_complete hr hn
    aesop

@[ext]
def RedEtaNorm.ext (h₁ h₂ : RedEtaNorm A B) : h₁ = h₂ := by
  match h₁ with
  | ⟨hr₁, hn₁⟩ =>
    match h₂ with
    | ⟨hr₂, hn₂⟩ =>
      dcc_simp_all

@[dcc_reduce, aesop safe destruct (rule_sets := [DccReduce])]
def RedEtaNorm.unique {A : Expr} (h₁ : RedEtaNorm A B) (h₂ : RedEtaNorm A C) : B = C :=
  match h₁, h₂ with
  | ⟨ha, hb⟩, ⟨hc, hd⟩ => norm_unique ha hb hc hd

def RedEtaNorm.heq (h₁ : RedEtaNorm A B) (h₂ : RedEtaNorm A C) : h₁ ≍ h₂ := by
  have heq := h₁.unique h₂
  cases h₁
  cases h₂
  congr!

def RedEtaNorm.elim_norm (hr : RedEtaNorm A B) (hn : IsNorm RedEta A) : B = A :=
  match hr with
  | ⟨hr, _hn⟩ => by
    have h := hn.unique_refl hr
    cases h
    grind

def RedEtaNorm.push_head {A : Expr} (hrt : RedEtaNorm A C) (hr : RedEta A B) : RedEtaNorm B C :=
  match hrt with
  | ⟨hrt, hn⟩ =>
    ⟨by
      have ⟨_, h₁, h₂⟩ := RedEta.instRedRel.globally_confluent.conf hrt (.single hr)
      exact hn.unique_refl h₁ ▸ h₂, hn⟩


syntax gen_dcc "→η" gen_dcc : term

open Dsl in
macro_rules
  | `($A:gen_dcc →η $B:gen_dcc) => `(RedEtaNorm (DCC $A) (DCC $B))

def eta_reduce_reduces {A B : Expr} (h : (reduce RedEta A).fst = B) : A →η B := by
  exact ⟨h ▸ reduce_sound rfl, h ▸ reduce_norm rfl⟩

end Expr
