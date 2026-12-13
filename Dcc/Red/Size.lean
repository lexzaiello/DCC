import Dcc.Attrs
import Dcc.Ast
import Dcc.Ast.Points
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases

open Dsl

/-
A measure of term size which decreases under the affine and eta reduction rules counted like such:

- AST terms which are combinators count themselves as an operation + 1
- Boxed terms are counted thrice, since pairs duplicate
  - ⟦β⟧⟨M, N⟩ &(x) = (M x, N x (M x))
- Computationally irrelevant points (e.g., type arguments) are also counted when
  they have relevance to eta reduction
- No terms have a size of zero, except injected constants (e.g., holes in eta reduction)
-/

namespace Expr

@[aesop norm (rule_sets := [DccSize]), dcc_size, grind]
def literal_size (e : Expr) : ℕ :=
  match e with
  | DCC (=.Rec B C) => B.literal_size + C.literal_size
  | DCC (: A x) => A.literal_size + x.literal_size
  | DCC (Subst A x) => A.literal_size + x.literal_size
  | DCC (Subst A B x) => A.literal_size + B.literal_size + x.literal_size
  | DCC ∗ => 1
  | DCC 𝟙 => 1
  | DCC 𝟘 => 1
  | DCC (= A x y) => (A.literal_size + x.literal_size + y.literal_size)
  | DCC (? m) => m.literal_size.succ
  | DCC 𝟙₂ => 1
  | DCC 𝟘₂ => 1
  | DCC 𝟚 => 1
  | DCC (𝟚.Rec motive x y) => motive.literal_size + x.literal_size + y.literal_size
  | DCC (𝟘.Rec motive) => motive.literal_size
  | DCC (Eql α)  => α.literal_size
  | DCC (=' α)  => α.literal_size
  | DCC (Refl α) => α.literal_size
  | DCC Sort _m => 1
  | DCC (Σ α β) => α.literal_size + β.literal_size
  | DCC (Σ' α β) => α.literal_size + β.literal_size
  | DCC (`β x) => β.literal_size + x.literal_size
  | DCC (,β x y) => β.literal_size + x.literal_size + y.literal_size
  | DCC (Id α)      => α.literal_size
  | DCC (Fst β)    => β.literal_size
  | DCC (Snd β)    => β.literal_size
  | DCC (Swap B C)    => B.literal_size + C.literal_size
  | DCC (Π α β) => α.literal_size + β.literal_size
  | DCC (∘ f g)  => f.literal_size + g.literal_size + 1
  | DCC (⟨,⟩β a b)   => β.literal_size + a.literal_size + a.literal_size + b.literal_size
  | DCC (!Λ α β x) => α.literal_size + β.literal_size + x.literal_size
  | DCC (Λ α β x) => α.literal_size + β.literal_size + x.literal_size
  | DCC (Eval α β x) => α.literal_size + β.literal_size + x.literal_size
  | DCC (!x)   => x.literal_size
  | DCC (*x)   => x.literal_size
  | DCC (&x)   => x.literal_size
  | DCC (!<> x)   => x.literal_size
  | DCC ($<> x)   => x.literal_size
  | DCC (f x) => f.literal_size + x.literal_size
  | .hole _ => 1

@[grind ., grind! .]
theorem literal_size_pos : 0 < literal_size e := by
  induction e <;> grind

@[aesop norm (rule_sets := [DccSize]), dcc_size, grind]
def size (e : Expr) : ℕ :=
  match e with
  | DCC (=.Rec B C) => B.size + C.size + 1
  | DCC (: _A x) => x.size + 1
  | DCC (Subst A x) => x.size * A.size.succ
  | DCC (Subst A B x) => A.size + B.size + x.size + 2
  | DCC ∗ => 1
  | DCC 𝟙 => 1
  | DCC 𝟘 => 1
  | DCC (= A x y) => (A.size + x.size + y.size) + 1
  | DCC (? m) => m.size.succ
  | DCC 𝟙₂ => 1
  | DCC 𝟘₂ => 1
  | DCC 𝟚 => 1
  | DCC (𝟚.Rec motive x y) => motive.size + x.size + y.size + 1
  | DCC (𝟘.Rec motive) => motive.size + 1
  | DCC (Eql α)  => α.size + 2
  | DCC (=' α)  => α.size + 2
  | DCC (Refl α) => α.size + 1
  | DCC Sort _m => 1
  | DCC (Σ α β) => α.size + β.size + 1
  | DCC (Σ' α β) => α.size + β.size + 2
  | DCC (`β x) => β.size + x.size + 1
  | DCC (,β x y) => β.size + x.size + y.size + 1
  | DCC (Id α)      => α.size + 1
  | DCC (Fst β)    => β.size + 1
  | DCC (Snd β)    => β.size + 1
  | DCC (Swap B C)    => B.size + C.size + 2
  | DCC (Π α β) => (α.size.succ * 2) + (β.size.succ * 2) + 5
  | DCC (∘ f g)  => (f.size.succ * 2) * g.size.succ
  | DCC (⟨,⟩β a b)   => 3 * (β.size + a.size + a.size + b.size + 3)
  | DCC (!Λ α β x) => (α.size * 2) + (6 * (β.size + 1)) + (x.size * 2) + 5
  | DCC (Λ α β x) => α.size + β.size + x.size + 2
  | DCC (Eval α β x) => α.size + β.size + x.size + 1
  | DCC (!x)   => x.size + 1
  | DCC (*x)   => x.size + 1
  | DCC (&x)   => x.size * 5 + 1
  | DCC (!<> x)   => x.size + 2
  | DCC ($<> x)   => x.size * 5 + 1
  | DCC (f x) => f.size + x.size
  | .hole _ => 0

/-@[grind .]
theorem size_pos : 0  = size e →  := by
  induction e <;> grind-/

@[grind .]
theorem point_size_lt : size ((Expr.points e).get n) < size e := by
  induction e
  any_goals (
    fin_cases n <;>(try (simp [points, Vector.get, size]); grind))
  any_goals (simp [points, Vector.get, size])

@[grind .]
theorem point_size_lt' : size ((Expr.points e).get ⟨n, h⟩) < size e := point_size_lt (n := ⟨n, h⟩)

theorem set_point_size_lt (h : n < point_arity e) (heq : Fin.mk n h = n₀) (hlt : p'.size < (e.points.get (Fin.mk n h)).size) : size (set_points e ((Expr.points e).set n p' h)) < e.size := by
  induction e
  any_goals (
    simp [point_arity] at h
    fin_cases n₀ <;> (
      cases heq
      simp [points, set_points, size]
      simp [points, Vector.get] at hlt
      grind))
  any_goals (
    cases heq
    simp [point_arity] at h)

/-
@[grind .]
theorem point_size_lt : size ((Expr.points e).get n) < size e := by
  induction e
  any_goals (
    fin_cases n <;>(simp [points, Vector.get, size]; grind))
  any_goals (simp [points, Vector.get, size])

@[grind .]
theorem point_size_lt' : size ((Expr.points e).get ⟨n, h⟩) < size e := point_size_lt (n := ⟨n, h⟩)

theorem set_point_size_lt (h : n < point_arity e) (heq : Fin.mk n h = n₀) (hlt : p'.size < (e.points.get (Fin.mk n h)).size) : size (set_points e ((Expr.points e).set n p' h)) < e.size := by
  induction e
  any_goals (
    simp [point_arity] at h
    fin_cases n₀ <;> (
      cases heq
      simp [points, set_points, size]
      simp [points, Vector.get] at hlt
      grind))
  any_goals (
    cases heq
    simp [point_arity] at h)
-/

@[grind ., grind →]
theorem size_prod_lex {e : Expr} {h₁ : n < point_arity e} : Prod.Lex (· < ·) (· < ·) ((e.points.get ⟨n, h₁⟩).size, sizeOf (e.points.get ⟨n, h₁⟩)) (e.size, sizeOf e) := by
  have hlt₀ := point_size_lt (e := e) (n := ⟨n, h₁⟩)
  if heq : (e.points.get ⟨n, h₁⟩).size = e.size then
    simp [heq]
    have hlt' : sizeOf (e.points.get ⟨n, h₁⟩) < sizeOf e := by
      cases e
      <;> (
        dsimp [point_arity] at h₁
        interval_cases n
        <;> (simp [points, Vector.get]; try grind))
    exact .right _ (by grind)
  else
    exact .left _ _ (by grind)

end Expr
