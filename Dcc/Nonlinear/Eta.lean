import Dcc.Ast
import Dcc.Ast.View
import Dcc.Ast.Points
import Dcc.Relation
import Mathlib.Tactic.IntervalCases
import Dcc.Nonlinear.Size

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
inductive RedEta : Expr → Expr → Prop
  -- η rules
  | curr_eval        : RedEta (DCC (Λ A B (Eval A₂ B₂ x))) x
  | eval_curr        : RedEta (DCC (Eval A B (Λ A₂ B₂ x))) x
  | comp_assoc       : RedEta (DCC (∘ (∘ x y) z)) (DCC (∘ x (∘ y z)))
  | eval_pair        : RedEta (DCC (Λ A B (∘ (Eval A₂ B₂ (Id A₃)) (⟨,⟩C (∘ x (Fst B₃)) (Λ A₄ B₄ (∘ (Snd B₅) (Fst B₆))))))) x
  | id_pair          : RedEta (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) (DCC (Id A))
  | point            : (n : ℕ)
    → (h   : n < point_arity e)
    → RedEta ((points e).get ⟨n, h⟩) p'
    → RedEta e (e.set_points ((points e).set n p'))
  | congr_fun        : RedEta f f' → RedEta (DCC (f x)) (DCC (f' x))
  | congr_arg        : RedEta x x' → RedEta (DCC (f x)) (DCC (f x'))

theorem RedEta.decreasing (h : RedEta A B) : literal_size B < literal_size A := by
  induction h
  any_goals (grind)
  case point =>
    expose_names
    cases_and_arity e
    any_goals (
      dcc_simp at h
      try (
        first
        | (
          interval_cases n
          any_goals (grind [set_points, points, Vector.get]))
        | (cases h; any_goals (grind [set_points, points, Vector.get]))))

def step_eta_head? (e : Expr) : Option ((e' : Expr) × PULift.{u + 1, 0} (RedEta e e')) :=
  open Dsl in match e with
  | (DCC (Λ A B (Eval A₂ B₂ x)))
  | (DCC (Eval A B (Λ A₂ B₂ x)))
  | (DCC (∘ (∘ x y) z))
  | (DCC (⟨,⟩C (Fst B) (Λ A B₂ (∘ (Snd B₃) (Fst B₄))))) => .some ⟨_, ⟨by constructor⟩⟩
  | _ => .none

def step_eta? (e : Expr) : Option ((e' : Expr) × PULift.{u + 1, 0} (RedEta e e')) :=
  open Dsl in match step_eta_head? e with
  | .some h => .some h
  | .none =>
    match e.cases_point_arity' with
    | .inl ⟨heq⟩ =>
      match e with
      | DCC? (f x) =>
        match f.step_eta?, x.step_eta? with
        | .some ⟨f', ⟨h₁⟩⟩, _ => .some ⟨(DCC? (f' x)), ⟨.congr_fun h₁⟩⟩
        | _, .some ⟨x', ⟨h₁⟩⟩ => .some ⟨(DCC? (f x')), ⟨.congr_arg h₁⟩⟩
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
termination_by e.literal_size
decreasing_by
  any_goals (grind)
  any_goals (exact size_lt_point)

instance : RedRel RedEta literal_size where
  run := step_eta?
  decreasing := RedEta.decreasing

theorem RedEta.conf_local (hr₁ : RedEta A B) (hr₂ : RedEta A C) : ∃ D, Relation.ReflTransGen RedEta B D ∧ Relation.ReflTransGen RedEta C D := by
  induction hr₁ generalizing C
  all_goals (cases hr₂)
  any_goals (exact ⟨_, .refl, .refl⟩)
  case curr_eval =>
    expose_names
    
    

end Expr
