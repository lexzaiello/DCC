import Dcc.Nonlinear.TriangleBeta

namespace Expr

theorem ParRed.diamond
  (hr₁ : A ⇒ᵦ B)
  (hr₂ : A ⇒ᵦ C)
  : B ⇒ᵦ #((devel A).1) ∧ C ⇒ᵦ #((devel A).1) :=
  ⟨hr₁.triangle (devel _).2, hr₂.triangle (devel _).2⟩

theorem Red.diamond
  (hr₁ : A →ᵦ B)
  (hr₂ : A →ᵦ C)
  : ∃ D, B ↠ᵦ D ∧ C ↠ᵦ D :=
  have ⟨h₁, h₂⟩ := hr₁.to_par_red.diamond hr₂.to_par_red
  ⟨_, h₁.to_red_star, h₂.to_red_star⟩

theorem ParRed.strip
  (hr₁ : A ⇒ᵦ B)
  (hr₂ : A ⇒ᵦ* C) : ∃ D, B ⇒ᵦ* D ∧ C ⇒ᵦ D := by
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

theorem par_red_conf
  (hrt₁ : A ⇒ᵦ* B)
  (hrt₂ : A ⇒ᵦ* C)
  : ∃ D, B ⇒ᵦ* D ∧ C ⇒ᵦ* D := by
  induction hrt₁ using Relation.ReflTransGen.head_induction_on generalizing C with
  | refl => exact ⟨_, hrt₂, .refl⟩
  | head hr₁ hrt₃ a_ih =>
    have ⟨D, h₁, h₂⟩ := hr₁.strip hrt₂
    have ⟨D, h₃, h₄⟩ := a_ih h₁
    have ⟨D, h₅, h₆⟩ := a_ih (hrt₃.trans h₃)
    exact ⟨_, h₃, .trans (.single h₂) h₄⟩

theorem red_conf
  (hr₁ : A ↠ᵦ B)
  (hr₂ : A ↠ᵦ C)
  : ∃ D, B ↠ᵦ D ∧ C ↠ᵦ D := by
  have hr₁' := hr₁.to_par_red
  have hr₂' := hr₂.to_par_red
  have ⟨D, h₁, h₂⟩ := hr₁'.par_red_conf hr₂'
  exact ⟨_, h₁.to_red, h₂.to_red⟩

end ReflTransGen

end Relation
