import Dcc.Ast
import Dcc.Ast.Points
import Dcc.Relation
import Dcc.Nonlinear.Red

namespace Expr

macro "cases_and_arity" tm:Lean.Parser.Tactic.elimTarget : tactic =>
  `(tactic| (cases $tm; try (any_goals (cases_arity)); expose_names))


set_option maxHeartbeats 2000000 in
mutual

/-
Goals (1)
A B A' : Expr
hr : A.ParRed B
f f' x x' : Expr
hr₁ : f.ParRed f'
hr₂ : x.ParRed x'
h_devel : (f.app x).Devel A'
h¹ : A = f.app x
h : B = f'.app x'
⊢ (f'.app x').ParRed A'
-/
theorem ParRed.diamond_congr
  (heq₁    : A = (DCC (f x)))
  (heq₂    : B = (DCC (f' x')))
  (hr₁     : ParRed f f')
  (hr₂     : ParRed x x')
  (h_devel : Devel (DCC (f x)) A')
  : ParRed (DCC (f' x')) A' := by
  cases heq₃ : h_devel
  case id =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    · constructor
      any_goals (exact ParRed.diamond (by assumption) (by assumption))
  case fstc =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    · cases hr₂
      any_goals (cases_arity)
      · apply ParRed.fstc
        expose_names
        any_goals (exact ParRed.diamond (by assumption) (by assumption))
  case sndc =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    · cases hr₂
      any_goals (cases_arity)
      · apply ParRed.sndc
        expose_names
        any_goals (exact ParRed.diamond (by assumption) (by assumption))
  case pair =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    · constructor
      · expose_names
        have hlt : 1 + sizeOf ((β.pair M N).points.get ⟨0, by simp [point_arity]⟩) + sizeOf x < sizeOf A := by
          cases heq₁
          simp [points, Vector.get]
          omega
        exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
  case eql =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    · expose_names
      cases h_2
      any_goals (cases_arity)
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
      · constructor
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
      · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
      · exact ParRed.diamond (by assumption) (by assumption)
      · exact ParRed.diamond (by assumption) (by assumption)
  case quot =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    constructor
    · exact ParRed.diamond (by assumption) (by assumption)
  case ind_w =>
    cases_and_arity hr₁
    iterate 2 (cases_and_arity h_5)
    cases_and_arity hr₂
    iterate 3 (cases_and_arity h_10)
    have ha := ParRed.diamond (by assumption) h
    have hb := ParRed.diamond (by assumption) h_1
    have hc := ParRed.diamond (by assumption) h_2
    have hd := ParRed.diamond (by assumption) h_3
    have he := ParRed.diamond (.point₃ (by simp [point_arity]) (by assumption) (by assumption) (by assumption)) h_4
    apply ParRed.ind_w
    <;> assumption
  case ind_eq =>
    cases hr₁
    iterate 3 (
      expose_names
      cases h_2
      any_goals (cases_arity))
    cases hr₂
    iterate 2 (
      expose_names
      cases h_8
      any_goals (cases_arity))
    cases_and_arity h_1
    cases_and_arity h_8
    cases_and_arity h_8
    · apply ParRed.ind_eq
      · expose_names
        have hlt : 1 + (1 + sizeOf ((B.ind_eq C case_refl).points.get ⟨2, by simp [point_arity]⟩) + sizeOf env) + sizeOf x < sizeOf A := by
          cases heq₁
          simp [points, Vector.get]
          omega
        exact ParRed.diamond (.congr (.congr (by assumption) (by assumption)) (by assumption))
                             (by assumption)
      · constructor
        · constructor
          · constructor
            · expose_names
              have hlt : sizeOf (B₂.refl.points.get ⟨0, by simp [point_arity]⟩) < sizeOf A := by
                cases heq₁
                simp [points, Vector.get]
                omega
              exact ParRed.diamond (by assumption) (by assumption)
            · rfl
          · exact ParRed.diamond (by assumption) (by assumption)
        · exact ParRed.diamond (by assumption) (by assumption)
  case ind_bool_false | ind_bool_true =>
    cases hr₁
    any_goals (cases_arity)
    expose_names
    cases h_1
    any_goals (cases_arity)
    cases hr₂
    any_goals (cases_arity)
    · constructor
      · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
  case comp =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    constructor
    · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    · exact ParRed.diamond (by assumption) (by assumption)
  case curr =>
    cases hr₁
    any_goals (cases_arity)
    expose_names
    cases h_2
    any_goals (cases_arity)
    constructor
    · exact ParRed.diamond (by assumption) (by assumption)
    · expose_names
      exact ParRed.diamond (.point₃ (e := (β.mkc y x)) rfl (by assumption) (by assumption) (by assumption)) (by assumption)
  case sigma =>
    expose_names
    cases hr₁
    any_goals (cases_arity)
    constructor
    · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
    · exact ParRed.diamond (.congr (by assumption) (by assumption)) (by assumption)
  case congr =>
    expose_names
    constructor
    <;> (exact ParRed.diamond (by assumption) (by assumption))
  case point₁ | point₂ | point₃ => grind [point_arity]
termination_by (sizeOf A, sizeOf B)
decreasing_by
  any_goals (decreasing_tactic)
  any_goals (
    cases heq₁
    simp [points]
    omega)

theorem ParRed.diamond (hr : A ⇒ᵦ B) (h_devel : Devel A A') : B ⇒ᵦ A' :=
  match heq : hr with
  | .point₁ heq hr₁ => sorry
  | .point₂ heq hr₁ hr₂ => sorry
  | .point₃ heq hr₁ hr₂ hr₃ => sorry
  | .refl_sort | .refl_top  | .refl_bot  | .refl_tintro
  | .refl_hole | .refl_bool | .refl_true | .refl_false
  | .refl_subst => by
    cases h_devel
    any_goals (cases_arity)
    any_goals (constructor)
  | .congr hr₁ hr₂ => by
    expose_names
    apply ParRed.diamond_congr h h_1 hr₁ hr₂ h_devel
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
  | .evalc hr₁ hr₂ | .eql hr₁ hr₂ | .ind_eq hr₁ hr₂ => by
    cases h_devel
    any_goals (cases_arity)
    case congr hn => exact (hn (by constructor)).elim
    case _ =>
      constructor
      any_goals (
        try simp_all
        try (exact ParRed.diamond (by assumption) (by assumption))
        try rfl)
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
termination_by (sizeOf A, sizeOf B)

end

end Expr

