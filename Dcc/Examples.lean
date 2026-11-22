import Dcc.Ast
import Dcc.Judge
import Dcc.Types

/-
Can quot be derived?

`(β, x) = Λ(α, Λ(
-/

open Dsl

#eval (DCC ((∘ (Snd (Id (Sort 1))) (Λ (Sort 1) (Id (Sort 1)) (Id (Σ (Sort 1) (Id (Sort 1)))))) 𝟙 ∗))

open Expr in
#eval (·.fst) <$> infer (DCC ((Λ (Sort 0) (Id (Sort 0)) (Id (Σ (Sort 0) (Id (Sort 0))))) 𝟙 ∗))

#eval (Std.format ∘ (·.fst)) <$> (DCC (∘ (Id Sort 1) (Id Sort 1))).infer
#eval (Std.format ∘ (·.fst)) <$> (DCC ((Id Sort 1) (Sort 0))).infer
#eval (DCC (`(Sort 1) Sort 1)).infer'
#eval (DCC (Λ (Sort 1) (`(Sort 1) Sort 1) (`(Σ (Sort 1) (`(Sort 1) Sort 1)) Sort 1))).infer'
#eval (DCC (Id (Σ (Sort 2) (Id Sort 2)))).infer'
#eval (DCC (Λ (Sort 2) (Id Sort 2) (Id (Σ (Sort 2) (Id Sort 2))))).infer'
#eval (DCC (`(Sort 1) Sort 1)).infer'
#eval (DCC (Λ (Sort 1) (`(Sort 1) Sort 1) (`(Σ (Sort 1) (`(Sort 1) Sort 1)) Sort 1))).infer'
#eval (Std.format ∘ (·.fst)) <$> (DCC ((Fst (Id Sort 2)) (,(Id Sort 2) (Sort 1) (Sort 0)))).infer
#eval (Std.format ∘ (·.fst)) <$> (DCC ((Snd (Id Sort 2)) (,(Id Sort 2) (Sort 1) (Sort 0)))).infer
#eval (Std.format ∘ (·.fst)) <$> (DCC ((∘ (Id Sort 1) (Id Sort 1)) (Sort 0))).infer

/-
Λ(Sort 1, `(Sort 1, Sort 1), `(Coup(`(Sort 1, Sort 1)), Sort 1))
Shuoldn't this reduce?

It does.
It does very nicely.

Pretty sure this is just because we need the top-level env rule.
-/


#eval Expr.infer' (DCC (Id Sort 1))
#eval (Expr.infer' (DCC (Fst (`(Sort 1) Sort 1))))
#eval Expr.infer' (DCC (Λ (Sort 1) (`(Sort 1) Sort 1) (Fst (`(Sort 1) Sort 1))))

-- B := `Sort 1 Sort
-- A := Sort 1
#eval (DCC (`Sort 1 (`(Sort 1) Sort 1))).infer'
#eval (DCC (Λ (Sort 1) (` (Sort 1) Sort 1) (Fst (` (Sort 1) Sort 1)))).infer'
#eval (DCC (Id Sort 1)).infer'
#eval (DCC (Λ (Sort 1) (` (Sort 1) Sort 1) (Fst (` (Sort 1) Sort 1)))).infer'

open Dsl in
#eval (DCC (∘ (Id (Sort 1)) (Id (Sort 1)))).infer'
open Dsl in
def mk_test_pair : Expr :=
  DCC ((⟨,⟩(Λ (Sort 1) (`(Sort 1) (Sort 1)) (`(Σ (Sort 1) (`(Sort 1) (Sort 1))) (Sort 1))) (Id Sort 1) (Λ Sort 1 (`(Sort 1) Sort 1) (Fst (`(Sort 1) Sort 1)))) (& Sort 0))

def test_pair : Except (TypeError mk_test_pair) Expr := (·.fst) <$> mk_test_pair.infer
#eval Expr.reduce_all (DCC (((`(Sort 2) (∘ (Σ (Sort 1) (`(Sort 1) (`(Sort 1) (Sort 1)))) (* (Sort 1)))) (! (Sort 1))) (& (Sort 0))))
--#eval GenericExpr.canonicalize
#eval test_pair

/-
Want to change pair type so that it aligns with the environment pattern.
Not necessary, since f and g are points.

why does β need to receive a couple? something with duplication I recall.
-/

#eval (Std.format ∘ (·.fst)) <$> (DCC (Id(Sort 1))).infer

def test_id_nested : Option Expr := do
  let ⟨t, _⟩ ← (DCC (Id Sort 1)).infer.toOption
  (·.fst) <$> (DCC ((Id t) (Id Sort 1) (Sort 0))).infer.toOption

#eval test_id_nested

/-
(some (Coup(`(Sort 1,
       (Σ(Λ(Sort 1, `(Sort 1, Sort 1),
            Π(`(Sort 1, Sort 1), Λ(Sort 1, `(Sort 1, Sort 1), `(Coup(`(Sort 1, Sort 1)), Coup(`(Sort 1, Sort 1))))) ∘
              Fst(`(Sort 1, Sort 1))))
          Sort 0)))))

this is exactly as expected, except the environment is discarded? Why?
I think this is due to the pair type.

this could actually be due to η-reduction...
-/

/-
Expected:

Coup(Σ(Λ(Sort 1, `(Sort 1, Sort 1),
            Π(`(Sort 1, Sort 1), Λ(Sort 1, `(Sort 1, Sort 1), `(Coup(`(Sort 1, Sort 1)), Coup(`(Sort 1, Sort 1))))) ∘
              Fst(`(Sort 1, Sort 1)))))
-/

/-

-/

--#eval (Std.format ∘ (·.fst)) <$> (DCC (⟨Id(Sort 1), ⟨Id(Sort 1), Λ(Sort 1, `(Sort 1, Sort 1), Id(Coup(`(Sort 1, Sort 1))))⟩⟩ (Sort 0))).infer

/-
This should eta reduce
(Λ(𝟙, Σ(`(𝟙, `(Sort 1, Sort 1))), `(Coup(Σ(`(𝟙, `(Sort 1, Sort 1)))), Sort 1)) ∗)


-/

/-

-/

-- (Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `(Coup(Id(Sort 2)), Sort 1))) Sort 1)

#eval (DCC (Id Sort 1)).infer'
#eval ((· == (DCC ((Π (`𝟙 (Sort 1)) (`𝟙 (`(Sort 1) (Sort 1)))) ∗)))∘ (·.fst)) <$> (DCC (Id Sort 1)).infer

/-
(Σ(`(𝟙, `((Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1), (Id(Sort 2) Sort 1)))) ∗)
(Σ(`(𝟙, `((Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1), Sort 1))) ∗)
-/

/-
(Σ(`(𝟙, `((Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1), (Id(Sort 2) Sort 1)))) ∗)

Coup(`((Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1), (Id(Sort 2) Sort 1)))

(Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1)
(Π(Id(Sort 2), Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1))) Sort 1)
-/

#eval (Std.format ∘ (·.fst)) <$> (DCC (Id Sort 1)).infer

/-
(Π(Id(Sort 2), `(Sort 2, (Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1)) Sort 1))) Sort 1)
^ this has a partially applied curr

we should not be applying env to f_β OR f_α.

expected

what is actual Id type?
-/

-- f_α := `(Sort 1, Sort 1)
/-
f_β := Λ(Sort 1, `(Sort 1, Sort 1),
         (Λ(𝟙, Σ(`(𝟙, `(Sort 1, Sort 1))), `((Σ(`(𝟙, Σ(`(𝟙, `(Sort 1, Sort 1))))) ∗), Sort 1)) ∗))
-/

#eval (·.fst) <$> (DCC (Λ (Sort 1) (`(Sort 1) Sort 1) (Fst (`(Sort 1) Sort 1)))).infer

#eval (DCC ((Π (Id Sort 2) (Λ (Sort 2) (Id Sort 2) (`(Σ (Sort 2) (Id Sort 2)) Sort 1))) Sort 1)).reduce_all


/-
Maybe my example is wrong? We should try it with the couple example from before.
-/

/-
(Σ(`(𝟙, `(Π(Id(Sort 2), `(Sort 2, (Λ(Sort 2, Id(Sort 2), `((Σ(`(𝟙, Id(Sort 2))) ∗), Sort 1)) Sort 1))), Sort 1))) ∗)

expected

fn type:
Π(Id(Sort 2), `(Sort 2, (Λ(Sort 2, Id(Sort 2), `((Coup(Id(Sort 2))) ∗), Sort 1)) Sort 1)))

Id(Sort 1)
-/

#eval (Std.format ∘ (·.fst)) <$> (DCC (Id Sort 1)).infer
#eval (DCC (Id Sort 1)).infer'

#eval (DCC (Id Sort 2)).infer'
#eval (DCC (refl (Id Sort 2))).infer'
#eval (DCC ((refl (Id Sort 2)) (& Sort 1) (& Sort 0))).infer'
#eval (DCC (refl(Id(Sort 2)))).infer'

--#eval (DCC Id(Sort 0)).infer'

/-
Example of being extensional:

(𝟚.Rec (`𝟙 (`𝟚 𝟚)) 𝟘₂ 𝟙₂)
-/

open Dsl Expr in
#eval reduce_all (DCC ((𝟚.Rec (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟚)) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟘₂)) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙₂))) ∗ 𝟙₂))
--#eval infer' (DCC (𝟚.Rec (`𝟙 (`𝟚 𝟚)) (`𝟙 (`𝟚 𝟘₂)) (`𝟙 (`𝟚 𝟙₂))))

open Dsl in
#eval Expr.infer' (DCC ((𝟚.Rec (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) (Sort 0))) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙)) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙))) ∗))

/-
(Λ 𝟚 ((𝟚.Rec (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) (Sort 0))) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙)) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟚))) ∗) (Snd ((𝟚.Rec (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) (Sort 0))) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙)) (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟚))) ∗)))
-/

/-
Identity function whose domain is determined by a boolean. Either 𝟙 or 𝟘
-/
def example_curr_bool_select (A B : Expr) : Expr :=
  -- If true, 𝟙, if false 𝟘
  let motive     := DCC (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) (Sort 0)))
  let case_true  := DCC (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) A))
  let case_false := DCC (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) B))
  let selector   := (DCC ((𝟚.Rec motive case_true case_false) ∗))
  DCC (Λ 𝟚 selector (Snd selector))

open Dsl in
#eval (·.fst) <$> Expr.infer (example_curr_bool_select (DCC 𝟙) (DCC (= 𝟙 ∗ ∗)))

open Dsl in
#eval (·.fst) <$> Expr.infer (DCC (#((example_curr_bool_select (DCC 𝟙) (DCC (= 𝟙 ∗ ∗)))) 𝟙₂ ∗))
/-
Messages here:
216:0:
Except.ok (DCC 𝟙)
-/

open Dsl in
#eval (·.fst) <$> Expr.infer (DCC (#((example_curr_bool_select (DCC 𝟙) (DCC (= 𝟙 ∗ ∗)))) 𝟘₂ ((refl (`𝟙 𝟙)) (& ∗) (& ∗))))
/-
Messages here:
216:0:
Except.ok (DCC 𝟙)
-/

/-
Messages here:
216:0:
Except.ok (DCC 𝟙)
-/

#eval Expr.reduce_all (DCC (#((example_curr_bool_select (DCC 𝟙) (DCC 𝟘))) 𝟙₂ ∗))
/-
Messages here:
223:0:
(DCC ∗)
-/

def eq_symm₀ (A x y : Expr) : Expr :=
  (DCC ((Λ 𝟙
           (`𝟙 (= A x y))
           (Snd (`𝟙 (= A x y)))) ∗))

#eval Expr.infer' (eq_symm₀ (DCC (Sort 0)) (DCC 𝟙) (DCC 𝟘))

open Dsl in
def eq_symm (u : Level) : Expr :=
  (DCC (Λ (Sort u) -- ∀ (A : Sort u)
          (Id (Sort u)) -- (x : A)
          (Λ (Σ (Sort u) (Id (Sort u)))
             (Fst (Id (Sort u))) -- (y : A)
             (Λ (Σ (Σ (Sort u) (Id (Sort u)))
                   (Fst (Id (Sort u))))
                -- Forms = A x y from context
                (Eval (Σ (Sort u) (Id (Sort u)))
                      (Fst (Id (Sort u)))
                      (Eval (Sort u)
                            (Id (Sort u))
                            (=' (Id (Sort u))))) -- (h : (= A x y))
                (Snd (Eval (Σ (Sort u) (Id (Sort u)))
                           (Fst (Id (Sort u)))
                           (Eval (Sort u)
                                 (Id (Sort u))
                                 (=' (Id (Sort u)))))) /- h -/))))

#eval Expr.infer' (eq_symm 1)
#eval Expr.infer' (DCC ((#(eq_symm 1) (Sort 0) 𝟙 𝟘)))
-- Flipping the equality (= (Sort 1) ((Id (Sort 1)) (Sort 0)) (Sort 0))
-- to plug in to (Id (= (Sort 1) (Sort 0) ((Id (Sort 1)) (Sort 0))))
#eval Expr.infer' (DCC ((#(eq_symm 2) (Sort 1) ((Id (Sort 1)) (Sort 0)) (Sort 0))
                        ((refl (Id (Sort 2))) (& (Sort 1)) (& (Sort 0)))))

/-
(= 𝟚 𝟙₂ 𝟘₂) → False
-/
open Dsl in
def Bool.neq : Expr :=
  let motive :=
    DCC ((𝟚.Rec (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) (Sort 0)))
                (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟙))
                (Λ 𝟙 (`𝟙 𝟚) (`(Σ 𝟙 (`𝟙 𝟚)) 𝟘)))
         ∗)
  let t_sigma_bool_top_or_bot :=
    DCC (Σ 𝟚 motive)
  (DCC ((Λ 𝟚 motive
           (Λ t_sigma_bool_top_or_bot
              (`t_sigma_bool_top_or_bot (= 𝟚 𝟙₂ 𝟘₂))
              (∘ (Snd motive)
                 (Fst (`t_sigma_bool_top_or_bot (= 𝟚 𝟙₂ 𝟘₂)))))) 𝟙₂ ∗))

#eval Expr.infer Bool.neq

/-
∀ (A : Sort u) (x y z : A), (= A x y) → (= A y z) → (= A x z)
-/
open Dsl in
def eq_trans (u : Level) : Expr :=
  (DCC (Λ (Sort u) -- ∀ (A : Sort u)
          (Id (Sort u)) -- (x : A)
          (Λ (Σ (Sort u) (Id (Sort u)))
             (Fst (Id (Sort u))) -- (y : A)
             (Λ (Σ (Σ (Sort u) (Id (Sort u)))
                   (Fst (Id (Sort u))))
                (∘ (Fst (Id (Sort u)))
                   (Fst (Fst (Id (Sort u))))) -- (z : A)
                (Λ (Σ (Σ (Σ (Sort u) (Id (Sort u)))
                         (Fst (Id (Sort u))))
                      (∘ (Fst (Id (Sort u)))
                         (Fst (Fst (Id (Sort u))))))
                   (∘ (Eval (Σ (Sort u) (Id (Sort u)))
                            (Fst (Id (Sort u)))
                            (Eval (Sort u)
                                  (Id (Sort u))
                                  (=' (Id (Sort u)))))
                      (Fst (∘ (Fst (Id (Sort u)))
                              (Fst (Fst (Id (Sort u)))))))-- (= A x y)
                   (Λ (Σ (Σ (Σ (Σ (Sort u) (Id (Sort u)))
                            (Fst (Id (Sort u))))
                         (∘ (Fst (Id (Sort u)))
                            (Fst (Fst (Id (Sort u))))))
                         (∘ (Eval (Σ (Sort u) (Id (Sort u)))
                                  (Fst (Id (Sort u)))
                                  (Eval (Sort u)
                                        (Id (Sort u))
                                        (=' (Id (Sort u)))))
                            (Fst (∘ (Fst (Id (Sort u)))
                                    (Fst (Fst (Id (Sort u))))))))
                      (∘ (Eval (Σ (Σ (Sort u) (Id (Sort u)))
                                  (Fst (Id (Sort u))))
                               (∘ (Fst (Id (Sort u)))
                                 (Fst (Fst (Id (Sort u)))))
                               (Eval (Σ (Sort u) (Id (Sort u)))
                                     (Fst (Id (Sort u)))
                                     (∘ (=' (Id (Sort u))) (Fst (Id (Sort u))))))
                         (Fst (∘ (Eval (Σ (Sort u) (Id (Sort u)))
                                       (Fst (Id (Sort u)))
                                       (Eval (Sort u)
                                             (Id (Sort u))
                                             (=' (Id (Sort u)))))
                                 (Fst (∘ (Fst (Id (Sort u)))
                                         (Fst (Fst (Id (Sort u))))))))) /- (h₂ : (= A y z)) -/
                      (Snd (∘ (Eval (Σ (Σ (Sort u) (Id (Sort u)))
                                    (Fst (Id (Sort u))))
                                 (∘ (Fst (Id (Sort u)))
                                   (Fst (Fst (Id (Sort u)))))
                                 (Eval (Σ (Sort u) (Id (Sort u)))
                                       (Fst (Id (Sort u)))
                                       (∘ (=' (Id (Sort u))) (Fst (Id (Sort u))))))
                           (Fst (∘ (Eval (Σ (Sort u) (Id (Sort u)))
                                         (Fst (Id (Sort u)))
                                         (Eval (Sort u)
                                               (Id (Sort u))
                                               (=' (Id (Sort u)))))
                                   (Fst (∘ (Fst (Id (Sort u)))
                                           (Fst (Fst (Id (Sort u)))))))))) /- Get out (= A y z), which has been
                                              substituted by (= A x y) to yield (= A x z)-/))))))


#eval Expr.infer' (eq_trans 0)

/-
Messages here:
364:0:
Except.ok (DCC
 ((Π (`𝟙 (Sort 0))
     (`𝟙 (Π (Id (Sort 0))
            (Λ (Sort 0) (Id (Sort 0))
               (Π (Fst (Id (Sort 0)))
                  (Λ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                     (Π (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                        (Λ (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                           (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                           (Π (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                       (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                 (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))))
                              (Λ (Σ (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                    (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0))))))
                                 (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                          (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                    (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))))
                                 (Π (∘ (Eval (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                             (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                                             (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                   (∘ (=' (Id (Sort 0))) (Fst (Id (Sort 0))))))
                                       (Fst (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                     (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                               (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))))))
                                    (Λ (Σ (Σ (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                             (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0))))))
                                          (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                   (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                             (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0))))))))
                                       (∘ (Eval (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                                (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                                                (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                      (∘ (=' (Id (Sort 0))) (Fst (Id (Sort 0))))))
                                          (Fst (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                        (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                                  (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))))))
                                       (∘ (∘ (Eval (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                                   (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                                                   (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                         (∘ (=' (Id (Sort 0))) (Fst (Id (Sort 0))))))
                                             (Fst (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                           (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                                     (Fst (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))))))
                                          (Fst (∘ (Eval (Σ (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0))))
                                                        (∘ (Fst (Id (Sort 0))) (Fst (Fst (Id (Sort 0)))))
                                                        (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                              (∘ (=' (Id (Sort 0))) (Fst (Id (Sort 0))))))
                                                  (Fst (∘ (Eval (Σ (Sort 0) (Id (Sort 0))) (Fst (Id (Sort 0)))
                                                                (Eval (Sort 0) (Id (Sort 0)) (=' (Id (Sort 0)))))
                                                          (Fst (∘ (Fst (Id (Sort 0)))
                                                                  (Fst (Fst (Id (Sort 0)))))))))))))))))))))))
  ∗))
-/

open Dsl in
#eval Expr.infer' (DCC (: (= 𝟙 ((Id 𝟙) ∗) ∗) ((refl (Id (Sort 0))) (& 𝟙) (& ∗))))

open Dsl in
#eval Expr.infer' (DCC (: (→ (= 𝟚 𝟙₂ 𝟘₂) 𝟘) Bool.neq))

#eval Expr.infer' (DCC (: (= (→ (Sort 0) (Sort 0)) (Id (Sort 0)) (∘ (Id (Sort 0)) (Id (Sort 0))))
                          ((refl (Id (Sort 1))) (& (→ (Sort 0) (Sort 0))) (& (Id (Sort 0))))))

open Dsl in
def ext₀ (A B f g : Expr) : Expr :=
  DCC (: (→ ((Π (`𝟙 (! (! A)))
                (`𝟙 (∘ (Eval (Σ A B)
                             (∘ B (Fst B))
                             (Eval A
                                   B
                                   (=' B)))
                       (⟨,⟩(Λ (! A) (`A A) (∘ B (Fst (`A A))))
                           (⟨,⟩(Λ A (`A A) (∘ B (Fst (`A A))))
                               (Id A)
                               (Λ A (`A A) (∘ f (Fst (`A A)))))
                           (Λ (! A)
                              (Σ' (`A A)
                                  (Λ A (`A A) (∘ f (Fst (`A A)))))
                              (∘ (∘ g (* A))
                                 (Fst (Σ' (`A A)
                                           (Λ A (`A A) (∘ f (Fst (`A A))))))))))))
             ∗)
            (= ((Π (`𝟙 A) (`𝟙 B)) ∗) f g))
         (Id (= ((Π (`𝟙 A) (`𝟙 B)) ∗) f g)))

#eval Expr.infer' (ext₀ (DCC (Sort 0)) (DCC (`(Sort 0) (Sort 0))) (DCC (Id (Sort 0))) (DCC (Id (Sort 0))))
