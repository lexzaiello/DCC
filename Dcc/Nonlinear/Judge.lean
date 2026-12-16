import Dcc.Attrs
import Dcc.Ast
import Dcc.Ast.Dsl
import Dcc.Ast.Points
import Dcc.Nonlinear.Types
import Dcc.Nonlinear.ConfBeta

namespace Expr

open Dsl in
inductive DefEq  : Expr → Expr → Prop
  | mk           : A ↠ᵦ B      → DefEq A B
  | symm         : DefEq A B   → DefEq B A
  | trans        : DefEq A B   → DefEq B C → DefEq A C
  | pi_cong      : DefEq B₁ B₂ → DefEq C₁ C₂ → DefEq (DCC (Π B₁ C₁)) (DCC (Π B₂ C₂))
  | eta_pi       : DefEq (DCC (B₁ x₁)) (DCC (B₂ x₂)) → DefEq (DCC (C₁ x₁)) (DCC (C₂ x₂)) → DefEq (DCC ((Π B₁ C₁) x₁)) (DCC ((Π B₂ C₂) x₂))
  | sigma_cong   : DefEq A₁ A₁ → DefEq B₁ B₂ → DefEq (DCC (Σ A₁ B₁)) (DCC (Σ A₂ B₂))
  | eq_cong      : DefEq A₁ A₂ → DefEq X₁ X₂ → DefEq Y₁ Y₂ → DefEq (DCC (= A₁ X₁ Y₁)) (DCC (= A₂ X₂ Y₂))
  | comp_cong    : DefEq x₁ x₂ → DefEq y₁ y₂ → DefEq (DCC (∘ x₁ y₁)) (DCC (∘ x₂ y₂))
  | eta_quot₁    : DefEq (DCC (`B₁ x₁)) (DCC ((Λ A₁ B₂ (`(Σ A B₃) x₁)) c))
  | eta_quot     : DefEq (DCC (`τ₁ (`τ₂ x))) (DCC (Λ τ₁ (`τ₁ τ₂) (`(Σ τ₁ (`τ₁ τ₂)) x)))
  | curr_fst     : DefEq (DCC ((Λ A B (∘ x (Fst B₂))) y)) (DCC (`(B y) (x y)))
  | quot_pi      : DefEq (DCC (Π (`τ₁ A) (`τ₁ B))) (DCC (`τ₁ ((Π (`𝟙 A) (`𝟙 B)) ∗)))
  | cong         : DefEq x₁ x₂ → DefEq y₁ y₂ → DefEq (DCC (x₁ y₁)) (DCC (x₂ y₂))
  | quot_cong    : DefEq B₁ B₂ → DefEq x₁ x₂ → DefEq (DCC (`B₁ x₁)) (DCC (`B₂ x₂))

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
def Nat'.B : Expr := (DCC (`𝟙 𝟚))
open Dsl in
def Nat'.C : Expr := (DCC (𝟚.Rec (`𝟙 (`𝟚 (Sort 0))) (`𝟙 (`𝟚 𝟙)) (`𝟙 (`𝟚 𝟘))))

open Dsl in
def Nat' : Expr := (DCC ((W Nat'.B Nat'.C) ∗))

scoped syntax "ℕ" : gen_dcc

macro_rules
  | `(DCC[$_ty] ℕ) => `(Expr.Nat')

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
                · exact DefEq.symm .quot_pi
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
          · exact DefEq.quot_pi.symm
          · apply DefEq.pi_cong .refl .eta_quot
    · exact .refl

theorem Nat'.judge : ℕ ∶ (Sort 1) := by
  apply Judge.conv
  · apply Judge.app
    · apply Judge.w (.quot .top .bool)
      · apply Judge.conv
        · apply Judge.ind_bool
          · exact Judge.quot₂' .top .bool .sort
          · apply Judge.conv
            · exact Judge.quot₂ .top .bool .top
            · apply DefEq.cong
              · apply DefEq.pi_cong .refl
                · exact DefEq.quot_cong .refl (.symm .quot_pi)
              · exact .refl
          · apply Judge.conv
            · exact Judge.quot₂ .top .bool .bot
            · apply DefEq.cong
              · apply DefEq.pi_cong .refl
                · exact DefEq.quot_cong .refl (.symm .quot_pi)
              · exact .refl
        · apply DefEq.cong
          · apply DefEq.pi_cong .refl
            · apply DefEq.quot_cong .refl
              apply DefEq.pi_cong .refl
              exact DefEq.eta_quot
          · exact .refl
    · exact Judge.quot_ty .tintro
  · apply DefEq.mk
    · exact .tail (.tail .refl (.congr_fun .quot)) .quot

open Dsl in
def Nat'.zero : Expr :=
  DCC ((W.Sup Nat'.B Nat'.C) ∗ 𝟘₂ ((𝟘.Rec (`𝟙 (`𝟘 ℕ))) ∗))

open Dsl in
def Nat'.succ : Expr := DCC
  (∘ ((W.Sup Nat'.B Nat'.C) ∗ 𝟙₂) (Λ ℕ (`ℕ 𝟙) (Snd (`ℕ 𝟙))))

open Dsl in
theorem Nat'.B.judge : Nat'.B ∶ (→ 𝟙 (Sort 1)) := .quot .top .bool

theorem Nat'.C.judge : Nat'.C ∶ #(w_C.type (DCC 𝟙) Nat'.B 0) := by
  apply Judge.conv
  · apply Judge.ind_bool (Judge.quot₂' .top .bool .sort)
    · apply Judge.conv
      · exact Judge.quot₂ .top .bool .top
      · apply DefEq.cong
        · apply DefEq.pi_cong .refl
          exact DefEq.quot_cong .refl (.symm .quot_pi)
        · exact .refl
    · apply Judge.conv
      · exact Judge.quot₂ .top .bool .bot
      · apply DefEq.cong
        · apply DefEq.pi_cong .refl
          exact DefEq.quot_cong .refl (.symm .quot_pi)
        · exact .refl
  · apply DefEq.cong
    · apply DefEq.pi_cong .refl
      apply DefEq.quot_cong .refl
      apply DefEq.pi_cong .refl .eta_quot
    · exact .refl

open Dsl in
theorem zero_well_typed : Nat'.zero ∶ ℕ := by
  apply Judge.conv
  · apply Judge.app
    · apply Judge.conv
      · apply Judge.app
        · apply Judge.conv
          · apply Judge.app
            · exact Judge.w_sup Nat'.B.judge Nat'.C.judge
            · exact Judge.quot_ty .tintro
          · exact DefEq.mk (.tail .refl (.congr_fun .quot))
        · apply Judge.conv .false (.symm (.mk (.tail .refl .quot)))
      · exact DefEq.mk (.tail .refl .curr)
    · apply Judge.conv
      · apply Judge.app
        · apply Judge.ind_bot
          · exact (Judge.quot₂ .top .bot Nat'.judge)
        · exact Judge.quot_ty .tintro
      · apply DefEq.trans
        · exact DefEq.mk (.tail .refl (.congr_fun .quot))
        · apply DefEq.eta_pi
          · apply DefEq.symm
            · apply DefEq.trans
              · exact DefEq.mk (.trans (.single .evalc) (.trans (.single .ind_bool_false) (.trans (.single (.congr_fun .quot)) (.single .quot))))
              · exact DefEq.symm (.mk (.single .quot))
          · apply DefEq.trans
            · exact DefEq.mk (.single .quot)
            · apply DefEq.symm
              apply DefEq.trans
              · exact DefEq.curr_fst
              · apply DefEq.quot_cong
                · exact DefEq.mk (.trans (.single .evalc) (.trans (.single .ind_bool_false) (.trans (.single (.congr_fun .quot)) (.single .quot))))
                · exact DefEq.mk (.trans (.single .comp) (.single (.congr_arg .fstc)))
  · apply DefEq.mk (.trans (.single .curr) (.trans (.single .comp) (.trans (.single (.congr_arg .fstc)) (.trans (.single .comp) (.single (.congr_arg .fstc))))))
    

end Expr
