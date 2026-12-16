import Dcc.Attrs
import Dcc.Ast
import Dcc.Ast.Dsl

namespace Expr

open Dsl in
def eq_ind.C.type (A B : Expr) (s : Level) : Expr :=
  (DCC ((Π (`𝟙 A)
           (`𝟙 (Π B
                  (Λ A B
                     (Π (∘ B (Fst B))
                        (Λ (Σ A B)
                           (∘ B (Fst B))
                           (Π (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                              (Λ (Σ (Σ A B) (∘ B (Fst B)))
                                 (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                 (Π (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                          (Eval (Σ A B) (∘ B (Fst B))
                                          (Eval A B (=' B))))
                                    (Λ (Σ (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B)))))
                                       (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                          (Eval (Σ A B) (∘ B (Fst B))
                                          (Eval A B (=' B))))
                                       (`(Σ (Σ (Σ (Σ A B) (∘ B (Fst B)))
                                               (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B)))))
                                            (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                                  (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                                  (Eval (Σ A B) (∘ B (Fst B))
                                                  (Eval A B (=' B)))))
                                         (Sort s)))))))))))) ∗))

open Dsl in
def eq_ind.type (A B C : Expr) : Expr :=
  (DCC ((Π (`𝟙 A)
           (`𝟙 (Π B
                  (Λ A B
                     (Π (∘ B (Fst B))
                        (Λ (Σ A B)
                           (∘ B (Fst B))
                           (Π (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                              (Λ (Σ (Σ A B) (∘ B (Fst B)))
                                 (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                 (Π (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                          (Eval (Σ A B) (∘ B (Fst B))
                                          (Eval A B (=' B))))
                                    (Λ (Σ (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B)))))
                                       (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                          (∘ (∘ B (Fst B)) (Fst (∘ B (Fst B))))
                                          (Eval (Σ A B) (∘ B (Fst B))
                                          (Eval A B (=' B))))
                                       C)))))))))) ∗))

open Dsl in
def eq_ind.case_refl.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 A)
          (`𝟙 (Π B
                 (Λ A B (Π (Eval A B (Eql B))
                           (Λ (Σ A B) (Eval A B (Eql B))
                                      (∘ (Eval (Σ (Σ A B) (∘ B (Fst B)))
                                               (∘ (Eval A B (Eql B))
                                                  (Fst (∘ B (Fst B))))
                                               (Eval (Σ A B)
                                                     (∘ B (Fst B))
                                                     (Eval A
                                                           B
                                                           C)))
                                         (⟨,⟩(Λ (Σ (Σ A B) (Eval A B (Eql B)))
                                                (`(Σ (Σ A B) (Eval A B (Eql B))) (Σ (Σ A B) (∘ B (Fst B))))
                                                (∘ (∘ (Eval A B (Eql B))
                                                      (Fst (Eval A B (Eql B))))
                                                   (Fst (`(Σ (Σ A B) (Eval A B (Eql B))) (Σ (Σ A B) (∘ B (Fst B)))))))
                                             (⟨,⟩(`(Σ (Σ A B) (Eval A B (Eql B))) (∘ B (Fst B)))
                                                 (Fst (Eval A B (Eql B)))
                                                 (`(Σ (Σ A B) (Eval A B (Eql B))) (Snd B)))
                                             (Λ (Σ (Σ A B) (Eval A B (Eql B)))
                                                (`(Σ (Σ A B) (Eval A B (Eql B))) (Σ (Σ A B) (∘ B (Fst B))))
                                                (∘ (Snd (Eval A B (Eql B)))
                                                   (Fst (`(Σ (Σ A B) (Eval A B (Eql B))) (Σ (Σ A B) (∘ B (Fst B))))))))))))))) ∗)

open Dsl in
def Swap.type (A B : Expr) : Expr :=
  DCC (→ (Σ A (`A B)) (Σ B (`B A)))

open Dsl in
@[dcc_judge] def curr.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B C)))) ∗) -- weaken α, keep x

open Dsl in
@[dcc_judge] abbrev curr.x.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 (Σ A B)) (`𝟙 C)) ∗)

open Dsl in
@[dcc_judge] abbrev comp.type (A C g : Expr) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (∘ C g))) ∗)

open Dsl in
@[dcc_judge] def eql.type (A B : Expr) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (`(Σ A B) (Sort 0)))))) ∗))

open Dsl in
@[dcc_judge] def eq_mk.type (A B : Expr) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (Π (∘ B (Fst B)) (Λ (Σ A B) (∘ B (Fst B)) (`(Σ (Σ A B) (∘ B (Fst B))) (Sort 0)))))))) ∗))

open Dsl in
@[dcc_judge] def refl.type (A B : Expr) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B
    (∘ (Eval (Σ A B)
             (∘ B (Fst B))
             (Eval A
                   B
                   (=' B)))
       (⟨,⟩(`(Σ A B) (∘ B (Fst B)))
           (Id (Σ A B))
           (`(Σ A B) (Snd B)))))))) ∗))

open Dsl in
@[dcc_judge] abbrev Eval.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 (Σ A B)) (`𝟙 (Eval A B C))) ∗)

open Dsl in
@[dcc_judge] abbrev Pair.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (Σ' B C))) ∗)

open Dsl in
@[dcc_judge] abbrev Pair.C.type (A B : Expr) (s : Level) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (`(Σ A B) (Sort s)))))) ∗))

open Dsl in
@[dcc_judge] abbrev snd.type (A B : Expr) : Expr :=
  (DCC ((Π (`𝟙 (Σ A B)) (`𝟙 (∘ B (Fst B)))) ∗))

open Dsl in
@[dcc_judge] abbrev ind_bool.motive.type (A : Expr) (s : Level) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π (`A 𝟚) (Λ A (`A 𝟚) (`(Σ A (`A 𝟚)) (Sort s)))))) ∗))

open Dsl in
@[dcc_judge] abbrev ind_bool.x.type (A motive : Expr) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π (`A 𝟚) motive))) ∗))

open Dsl in
@[dcc_judge] abbrev ind_bool.type (A motive : Expr) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π (`A 𝟚) motive))) ∗))

open Dsl in
@[dcc_judge] abbrev eval.type (A B C : Expr) : Expr :=
  (DCC ((Π (`𝟙 (Σ A B)) (`𝟙 (Eval A B C))) ∗))

open Dsl in
@[dcc_judge] abbrev w_sup.f.type (A B C : Expr) : Expr :=
  DCC (Π (Eval A B C) (Λ (Σ A B) (Eval A B C) (∘ (∘ (W B C) (Fst B)) (Fst (Eval A B C)))))

open Dsl in
@[dcc_judge] abbrev w_sup.type (A B C : Expr) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (Π #(w_sup.f.type A B C) (Λ (Σ A B) #(w_sup.f.type A B C) (∘ (∘ (W B C) (Fst B)) (Fst #(w_sup.f.type A B C))))))))) ∗)

open Dsl in
@[dcc_judge] abbrev ind_bot.motive.type (A : Expr) (v : Level) : Expr :=
  DCC (→ A (→ 𝟘 (Sort v)))

open Dsl in
@[dcc_judge] abbrev ind_bot.type (A motive : Expr) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (Π (`A 𝟘) motive))) ∗)

open Dsl in
@[dcc_judge] abbrev w_C.type (A B : Expr) (v : Level) : Expr :=
  (DCC ((Π (`𝟙 A) (`𝟙 (Π B (Λ A B (`(Σ A B) (Sort v)))))) ∗))

open Dsl in
@[dcc_judge] abbrev w_motive.type (A B C : Expr) (s : Level) : Expr :=
  DCC ((Π (`𝟙 A) (`𝟙 (Π (W B C) (Λ A (W B C) (`(Σ A (W B C)) (Sort s)))))) ∗)

open Dsl in
@[dcc_judge] abbrev w_rec.type (A B C motive : Expr) : Expr :=
  let τ_f := DCC (Π (Eval A B C) (Λ (Σ A B) (Eval A B C) (∘ (∘ (W B C) (Fst B)) (Fst (Eval A B C)))))
  let τ_e_τ_f_b := DCC (Π (∘ (Eval A B C) (Fst τ_f))
                         (Λ (Σ (Σ A B) τ_f)
                            (∘ (Eval A B C) (Fst τ_f))
                             (Eval (Σ (Σ A B) τ_f)
                                   (∘ (Eval A B C) (Fst τ_f))
                                   (Eval (Σ A B) τ_f (∘ motive (Fst B))))))
  let τ_e := DCC (Π B (Λ A B
                  (Π τ_f (Λ (Σ A B) τ_f
                   (Π τ_e_τ_f_b
                     (Λ (Σ (Σ A B) τ_f)
                        τ_e_τ_f_b
                        (∘ (Eval A (W B C) motive)
                           (⟨,⟩(Λ (Σ (Σ (Σ A B) τ_f) τ_e_τ_f_b)
                                  (`(Σ (Σ (Σ A B) τ_f) τ_e_τ_f_b) A)
                                  (∘ (W B C)
                                     (Snd (`(Σ (Σ (Σ A B) τ_f) τ_e_τ_f_b) A))))
                                  (∘ (∘ (Fst B) (Fst τ_f)) (Fst τ_e_τ_f_b))
                                  (∘ (Eval (Σ A B)
                                           τ_f
                                           (Eval A
                                                 B
                                                 (Λ A
                                                    B
                                                    (Λ (Σ A B)
                                                       τ_f
                                                       (Λ (Σ (Σ A B) τ_f)
                                                          (`(Σ (Σ A B) τ_f) A)
                                                          (∘ (W.Sup B C) (Fst (`(Σ (Σ A B) τ_f) A)))))))) (Fst τ_e_τ_f_b))))))))))
  DCC ((Π (`𝟙 A) (`𝟙 (Π τ_e (Λ A τ_e (Π (∘ (W B C) (Fst τ_e)) (Λ (Σ A τ_e) (∘ (W B C) (Fst τ_e)) (Eval (Σ A τ_e) (∘ (W B C) (Fst τ_e)) (∘ motive (Fst τ_e))))))))) ∗)

end Expr
