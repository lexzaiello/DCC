import Dcc.Compile.Core

#eval (dcc_share (fun (x : Bool) => x))
#eval (LExpr.lam (.share_ty 1 (.const (.sort 0))) (.bvar 0))
#eval Std.format (dcc_compile (fun (x : Bool) => x))
#eval (·.fst) <$> Expr.infer (dcc_compile (fun (x : Bool) => x))
#eval Expr.infer' (dcc_compile (fun (x : Sort 0) => x))
#eval dcc_share (fun (α : Type) (x : α) => x)
#eval (dcc_share (fun (α : Type) (x : α) => x))
#eval Std.format (dcc_compile (fun (α : Type) (x : α) => x))
#eval Std.format (dcc_compile (fun (α : Type) (x : α) => x))
#eval (·.fst) <$> Expr.infer (dcc_compile (fun (α : Type) (x : α) => x))
#eval (·.fst) <$> Expr.infer (dcc_compile ((fun (α : Prop) (x : α) => x) True True.intro))
#eval dcc_share (fun (α : Sort 2) (x : α) => (fun (x : α) => x) x)
#eval Std.format (dcc_compile ((fun (α : Sort 2) (x : α) => (fun (x : α) => x) x)))
#eval Expr.infer' (dcc_compile ((fun (α : Sort 2) (x : α) => (fun (x : α) => x) x)))

open Dsl in
#eval Expr.infer' (DCC (⟨,⟩(Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (∘ (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2))))) (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))))))) (Id (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (∘ (Snd (Snd (`𝟙 (Sort 2)))) (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))))))))

/-
Comp should also have a rule to recognize dependent composition with sigma

g : (x : (! A)) → ((Σ' (`A B) (Λ A (`A B) (∘ C (Snd (`A B))))) x)
f : (x : Σ B C) → D x
-/

open Dsl in
#eval Expr.infer' (DCC (Eval (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2)))))
                  (Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2)))))
                     (Snd (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2)))))))))

open Dsl in
#eval Expr.infer' (DCC (Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))
                (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))))
                (∘ (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2)))))
                   (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))))))))
open Dsl in
#eval Expr.infer' (DCC (Id (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))))
open Dsl in
#eval Expr.infer' (DCC (Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))
                                                 (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2)))
                                                                                   (Snd (`𝟙 (Sort 2)))))
                                                 (∘ (Snd (Snd (`𝟙 (Sort 2))))
                                                    (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙
                                                                                              (`𝟙 (Sort 2)))
                                                                                           (Snd (`𝟙 (Sort 2)))))))))

open Dsl in
#eval Expr.infer' (DCC (⟨,⟩(Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (∘ (∘ (Snd (`𝟙 (Sort 2))) (Fst (Snd (`𝟙 (Sort 2))))) (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))))))) (Id (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (Λ (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))) (∘ (Snd (Snd (`𝟙 (Sort 2)))) (Fst (`(Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2)))) (Σ (Σ 𝟙 (`𝟙 (Sort 2))) (Snd (`𝟙 (Sort 2))))))))))
