import Dcc.Attrs
import Dcc.Ast
import Dcc.Ast.Dsl
import Dcc.Ast.Points
import Dcc.Nonlinear.Types
import Dcc.Nonlinear.ConfBeta

namespace Expr

open Dsl in
inductive HeadSame : Expr → Expr → Type
  | ind_w    : HeadSame (DCC (W.Rec B₁ C₁ motive₁)) (DCC (W.Rec B₂ C₂ motive₂))
  | sup_w    : HeadSame (DCC (W.Sup B₁ C₁)) (DCC (W.Sup B₂ C₂))
  | w        : HeadSame (DCC (W B₁ C₁)) (DCC (W B₂ C₂))
  | ind_eq   : HeadSame (DCC (=.Rec B₁ C₁ case_refl₁)) (DCC (=.Rec B₂ C₂ case_refl₂))
  | subst    : HeadSame (DCC (Subst A₁ B₁ x₁)) (DCC (Subst A₂ B₂ x₂))
  | hole     : HeadSame (DCC (? A₁)) (DCC (? A₂))
  | ind_bot  : HeadSame (DCC (𝟘.Rec B₁)) (DCC (𝟘.Rec B₂))
  | ind_bool : HeadSame (DCC (𝟚.Rec motive₁ x₁ y₁)) (DCC (𝟚.Rec motive₂ x₂ y₂))
  | eq       : HeadSame (DCC (= A₁ x₁ y₁)) (DCC (= A₂ x₂ y₂))
  | eql      : HeadSame (DCC (Eql A₁)) (DCC (Eql A₂))
  | eq_mk    : HeadSame (DCC (=' A₁)) (DCC (=' A₂))
  | refl     : HeadSame (DCC (Refl A₁)) (DCC (Refl A₂))
  | sigma    : HeadSame (DCC (Σ A₁ B₁)) (DCC (Σ A₂ B₂))
  | sigma'   : HeadSame (DCC (Σ' B₁ C₁)) (DCC (Σ' B₂ C₂))
  | quot     : HeadSame (DCC (`B₁ x₁)) (DCC (`B₂ x₂))
  | id       : HeadSame (DCC (Id A₁)) (DCC (Id A₂))
  | fst      : HeadSame (DCC (Fst A₁)) (DCC (Fst A₂))
  | snd      : HeadSame (DCC (Snd A₁)) (DCC (Snd A₂))
  | swap     : HeadSame (DCC (Swap A₁ B₁)) (DCC (Swap A₂ B₂))
  | pi       : HeadSame (DCC (Π A₁ B₁)) (DCC (Π A₂ B₂))
  | comp     : HeadSame (DCC (∘ x₁ y₁)) (DCC (∘ x₂ y₂))
  | pair     : HeadSame (DCC (⟨,⟩B₁ x₁ y₁)) (DCC (⟨,⟩B₂ x₂ y₂))
  | curr     : HeadSame (DCC (Λ A₁ B₁ x₁)) (DCC (Λ A₂ B₂ x₂))
  | eval     : HeadSame (DCC (Eval A₁ B₁ x₁)) (DCC (Λ A₂ B₂ x₂))

/-
(∘ (`B x) (Λ A B₂ y)) = (`A x)
-/

open Dsl in
inductive DefEq  : Expr → Expr → Prop
  | mk           : A ↠ᵦ B      → DefEq A B
  | symm         : DefEq A B   → DefEq B A
  | trans        : DefEq A B   → DefEq B C → DefEq A C
  | eta_pi       : DefEq (DCC (B₁ x₁)) (DCC (B₂ x₂)) → DefEq (DCC (C₁ x₁)) (DCC (C₂ x₂)) → DefEq (DCC ((Π B₁ C₁) x₁)) (DCC ((Π B₂ C₂) x₂))
  | eta_quot₁    : DefEq (DCC (`B₁ x₁)) (DCC ((Λ A₁ B₂ (`(Σ A B₃) x₁)) c))
  | eta_quot     : DefEq (DCC (`τ₁ (`τ₂ x))) (DCC (Λ τ₁ (`τ₁ τ₂) (`(Σ τ₁ (`τ₁ τ₂)) x)))
  | curr_fst     : DefEq (DCC ((Λ A B (∘ x (Fst B₂))) y)) (DCC (`(B y) (x y)))
  | quot_pi      : DefEq (DCC (Π (`τ₁ (B x)) (`τ₁ (C x)))) (DCC (`τ₁ ((Π B C) x)))
  | quot_curr    : DefEq (DCC (∘ (`B x) (Λ A B₂ y))) (DCC (`A x))
  | cong         : DefEq x₁ x₂ → DefEq y₁ y₂ → DefEq (DCC (x₁ y₁)) (DCC (x₂ y₂))
  | point₁       : (heq₁ : point_arity e₁ = 1)
    → (heq₂ : point_arity e₂ = 1)
    → (HeadSame e₁ e₂)
    → DefEq (e₁.points.get ⟨0, by simp [heq₁]⟩) (e₂.points.get ⟨0, by simp [heq₂]⟩)
    → DefEq e₁ e₂
  | point₂       : (heq₁ : point_arity e₁ = 2)
    → (heq₂ : point_arity e₂ = 2)
    → (HeadSame e₁ e₂)
    → DefEq (e₁.points.get ⟨0, by simp [heq₁]⟩) (e₂.points.get ⟨0, by simp [heq₂]⟩)
    → DefEq (e₁.points.get ⟨1, by simp [heq₁]⟩) (e₂.points.get ⟨1, by simp [heq₂]⟩)
    → DefEq e₁ e₂
  | point₃       : (heq₁ : point_arity e₁ = 3)
    → (heq₂ : point_arity e₂ = 3)
    → (HeadSame e₁ e₂)
    → DefEq (e₁.points.get ⟨0, by simp [heq₁]⟩) (e₂.points.get ⟨0, by simp [heq₂]⟩)
    → DefEq (e₁.points.get ⟨1, by simp [heq₁]⟩) (e₂.points.get ⟨1, by simp [heq₂]⟩)
    → DefEq (e₁.points.get ⟨2, by simp [heq₁]⟩) (e₂.points.get ⟨2, by simp [heq₂]⟩)
    → DefEq e₁ e₂

scoped syntax gen_dcc "≡" gen_dcc : term

macro_rules
  | `(term| $A:gen_dcc ≡ $B:gen_dcc) => `(DefEq (DCC $A) (DCC $B))

open Dsl in
inductive Judge : Expr → Expr → Prop
  | sort        : Judge (DCC (Sort m)) (DCC (Sort m + 1))
  | top         : Judge (DCC 𝟙) (DCC Sort 0)
  | bot         : Judge (DCC 𝟘) (DCC Sort 0)
  | tintro      : Judge (DCC ∗) (DCC 𝟙)
  | bool        : Judge (DCC 𝟚) (DCC (Sort 1))
  | true        : Judge (DCC 𝟙₂) (DCC 𝟚)
  | false       : Judge (DCC 𝟘₂) (DCC 𝟚)
  | id          : Judge A (DCC (Sort u)) → Judge (DCC (Id A)) (DCC (→ A A))
  | quot        : Judge B (DCC (Sort v)) → Judge x A → Judge (DCC (`B x)) (DCC (→ B A))
  | eq_mk       : Judge B (DCC (→ A (Sort v)))
    → Judge (DCC (=' B)) (eq_mk.type A B)
  | refl        : Judge B (DCC (→ A (Sort v)))
    → Judge (DCC (Refl B)) (refl.type A B)
  | comp        : Judge x (DCC ((Π (`𝟙 B) (`𝟙 C)) ∗))
    → Judge y (DCC (→ A B))
    → Judge (DCC (∘ x y)) (comp.type A C y)
  | curr        : Judge A (DCC Sort u)
    → Judge B (DCC (→ A (Sort v)))
    → Judge x (DCC ((Π (`𝟙 (Σ A B)) (`𝟙 C)) ∗))
    → Judge (DCC (Λ A B x)) (curr.type A B C)
  | fst         : Judge B (DCC (→ A (Sort v)))
    → Judge (DCC (Fst B)) (DCC (→ (Σ A B) A))
  | snd         : Judge B (DCC (→ A (Sort v)))
    → Judge (DCC (Snd B)) (snd.type A B)
  | w           : Judge B (DCC (→ A (Sort u)))
    → Judge C (w_C.type A B v)
    → Judge (DCC (W B C)) (DCC (→ A (Sort (max u v))))
  | w_sup       : Judge B (DCC (→ A (Sort u)))
    → Judge C (w_C.type A B v)
    → Judge (DCC (W.Sup B C)) (w_sup.type A B C)
  | w_ind       : Judge B (DCC (→ A (Sort u)))
    → Judge C (w_C.type A B v)
    → Judge motive (w_motive.type A B C s)
    → Judge (DCC (W.Rec B C motive)) (w_rec.type A B C motive)
  | ind_bool    : Judge motive (ind_bool.motive.type A s)
    → Judge x (ind_bool.x.type A motive)
    → Judge y (ind_bool.x.type A motive)
    → Judge (DCC (𝟚.Rec motive x y)) (ind_bool.type A motive)
  | ind_bot     : Judge motive (ind_bot.motive.type A u)
    → Judge (DCC (𝟘.Rec motive)) (ind_bot.type A motive)
  | ind_eq      : Judge B (DCC (→ A Sort v))
    → Judge C (eq_ind.C.type A B s)
    → Judge case_refl (eq_ind.case_refl.type A B C)
    → Judge (DCC (=.Rec B C case_refl)) (eq_ind.type A B C)
  | eval        : Judge A (DCC (Sort u))
    → Judge B (DCC (→ A (Sort v)))
    → Judge x (DCC ((Π (`𝟙 A) (`𝟙 (Π B C))) ∗))
    → Judge (DCC (Eval A B x)) (eval.type A B C)
  | sigma'      : Judge B (DCC (→ A (Sort u)))
    → Judge C (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (`(Σ A B) (Sort v)))))) ∗))
    → Judge (DCC (Σ' B C)) (DCC (→ A (Sort (max u v))))
  | sigma       : Judge A (DCC Sort u)
    → Judge B (DCC (→ A (Sort v)))
    → Judge (DCC (Σ A B)) (DCC (Sort (max u v)))
  | pair        : Judge C (Pair.C.type A B s)
    → Judge x (DCC ((Π (`𝟙 A) (`𝟙 B)) ∗))
    → Judge y (DCC ((Π (`𝟙 A) (`𝟙 (Π B C))) ∗))
    → Judge (DCC (⟨,⟩C x y)) (Pair.type A B C)
  | mkc         : Judge B (DCC (→ A (Sort v)))
    → Judge x A
    → Judge y (DCC (B x))
    → Judge (DCC (,B x y)) (DCC (Σ A B))
  | pi          : Judge B (DCC (→ A (Sort u)))
    → Judge C (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (`(Σ A B) (Sort v)))))) ∗))
    → Judge (DCC (Π B C)) (DCC (→ A (Sort (max u v))))
  /-
    B env indicates type of (x : A)
    C env x y (= (B env) x y) determines the motive
  -/
  | conv        : Judge x A → A ≡ B → Judge x B
  | app         : Judge f (DCC ((Π B C) xf))
    → Judge x (DCC (B xf))
    → Judge (DCC (f x)) (DCC (C xf x))

open Dsl in
example : (`B x) ≡ ((Λ A₁ B₂ (`(Σ A₂ B₃) x)) y) := .eta_quot₁

syntax gen_dcc "∶" gen_dcc : term

macro_rules
  | `($A:gen_dcc ∶ $B:gen_dcc) => `(Expr.Judge (DCC $A) (DCC $B))

open Dsl in
theorem Judge.quot_ty (h : x ∶ A) : x ∶ ((`B A) c) :=
  .conv h (.symm (.mk (.single .quot)))

namespace DefEq

open Dsl in
theorem quot₂ (h : A ≡ B) : ((`τ₁ (`τ₂ A)) c₁ c₂) ≡ B := .trans (.mk (.tail (.tail .refl (.congr_fun .quot)) .quot)) h

theorem refl : A ≡ A := .mk .refl

end DefEq

open Dsl in
theorem DefEq.pi_cong (h₁ : B₁ ≡ B₂) (h₂ : C₁ ≡ C₂) : (Π B₁ C₁) ≡ (Π B₂ C₂) :=
  .point₂ rfl rfl (by constructor) h₁ h₂

open Dsl in
theorem DefEq.quot_cong (h₁ : B₁ ≡ B₂) (h₂ : x₁ ≡ x₂) : (`B₁ x₁) ≡ (`B₂ x₂) :=
  .point₂ rfl rfl (by constructor) h₁ h₂

open Dsl in
theorem DefEq.curr_cong (h₁ : A₁ ≡ A₂) (h₂ : B₁ ≡ B₂) (h₃ : x₁ ≡ x₂) : (Λ A₁ B₁ x₁) ≡ (Λ A₂ B₂ x₂) :=
  .point₃ rfl rfl (by constructor) h₁ h₂ h₃

open Dsl in
theorem DefEq.sigma_cong (h₁ : B₁ ≡ B₂) (h₂ : C₁ ≡ C₂) : (Σ B₁ C₁) ≡ (Σ B₂ C₂) :=
  .point₂ rfl rfl (by constructor) h₁ h₂

open Dsl in
theorem DefEq.quot_pi' : (Π (`τ₁ A) (`τ₁ B)) ≡ (`τ₁ ((Π (`𝟙 A) (`𝟙 B)) ∗)) := by
  apply DefEq.symm
  · apply DefEq.trans
    · exact .symm DefEq.quot_pi
    · apply DefEq.pi_cong
      · exact DefEq.quot_cong .refl (.mk (.single .quot))
      · exact DefEq.quot_cong .refl (.mk (.single .quot))

theorem Judge.mk_id (h₁ : A ∶ (Sort u)) (h₂ : x ∶ A) : ((Id A) x) ∶ A :=
  .conv (.app (.id h₁) h₂.quot_ty) (DefEq.refl.quot₂)

open Dsl in
theorem Judge.mk_arrow (h₁ : A ∶ Sort u) (h₂ : B ∶ Sort v) : (→ A B) ∶ (Sort (max u v)) := by
  apply Judge.conv
  · apply Judge.app
    · apply Judge.pi
      · exact .quot .top h₁
      · apply Judge.conv
        · exact .quot .top (.quot h₁ h₂)
        · apply DefEq.cong
          · apply DefEq.pi_cong
            · exact .refl
            · apply DefEq.quot_cong .refl
              · apply DefEq.trans
                · exact DefEq.symm .quot_pi'
                · apply DefEq.symm
                  · apply DefEq.pi_cong .refl
                    · exact DefEq.eta_quot.symm
          · exact .refl
    exact Judge.tintro.quot_ty
  · exact DefEq.quot₂ .refl

open Dsl in
theorem Judge.quot₂ (h₁ : A ∶ Sort u) (h₂ : B ∶ Sort v) (h₃ : x ∶ τ) : (`A (`B x)) ∶ (→ A (→ B τ)) :=
  .quot h₁ (.quot h₂ h₃)

open Dsl in
theorem Judge.quot₂' (h₁ : A ∶ Sort u) (h₂ : B ∶ Sort v) (h₃ : x ∶ τ) : (`A (`B x)) ∶ ((Π (`𝟙 A) (`𝟙 (Π (`A B) (Λ A (`A B) (`(Σ A (`A B)) τ))))) ∗) := by
  apply Judge.conv (Judge.quot₂ h₁ h₂ h₃)
  · apply DefEq.cong
    · apply DefEq.pi_cong .refl
      · apply DefEq.quot_cong .refl
        · apply DefEq.trans
          · exact DefEq.quot_pi'.symm
          · apply DefEq.pi_cong .refl .eta_quot
    · exact .refl

end Expr
