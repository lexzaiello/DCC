import Dcc.Ast.Core

namespace Dsl

declare_syntax_cat gen_dcc

scoped syntax "(W" gen_dcc+ ")"                              : gen_dcc
scoped syntax "(W.Sup" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(W.Rec" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(Subst" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(=.Rec" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(𝟘.Rec" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(𝟚.Rec" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(⊥.Rec" gen_dcc+ ")"                          : gen_dcc
scoped syntax "(Bool.Rec" gen_dcc+ ")"                       : gen_dcc
scoped syntax "(hole" term ")"                               : gen_dcc
scoped syntax "𝟙₂"                                           : gen_dcc
scoped syntax "True"                                         : gen_dcc
scoped syntax "⊤"                                            : gen_dcc
scoped syntax "⊥"                                            : gen_dcc
scoped syntax "Bool"                                         : gen_dcc
scoped syntax "𝟘₂"                                           : gen_dcc
scoped syntax "𝟚"                                            : gen_dcc
syntax "(!<>" gen_dcc ")"                                    : gen_dcc
syntax "($<>" gen_dcc ")"                                    : gen_dcc
syntax "(*" gen_dcc ")"                                      : gen_dcc
scoped syntax "(!" gen_dcc ")"                               : gen_dcc
syntax "(&" gen_dcc ")"                                      : gen_dcc
syntax "(="  gen_dcc gen_dcc gen_dcc ")"                     : gen_dcc
syntax "(Eval" gen_dcc+ ")"                                  : gen_dcc
syntax "(Eval'" gen_dcc+ ")"                                 : gen_dcc
syntax "(Eql" gen_dcc+ ")"                                   : gen_dcc
syntax "(='" gen_dcc+ ")"                                    : gen_dcc
syntax "(Refl" gen_dcc+ ")"                                  : gen_dcc
syntax "#(" term ")"                                         : gen_dcc
syntax "𝟙"                                                   : gen_dcc
syntax "∗"                                                   : gen_dcc
syntax "𝟘"                                                   : gen_dcc
scoped syntax:max "(`" gen_dcc+ ")"                          : gen_dcc
syntax:max "(Id" gen_dcc+ ")"                                : gen_dcc
syntax:max "(Fst" gen_dcc+ ")"                               : gen_dcc
syntax:max "(Swap" gen_dcc+ ")"                              : gen_dcc
syntax:max "(Snd" gen_dcc+ ")"                               : gen_dcc
scoped syntax "(Σ" gen_dcc gen_dcc ")"                       : gen_dcc
scoped syntax "(Σ'" gen_dcc gen_dcc ")"                      : gen_dcc
syntax "const(" term ")"                                     : gen_dcc
syntax:max (priority := high) "(Λ" gen_dcc+ ")"              : gen_dcc
syntax:max (priority := high) "(Λ'" gen_dcc+ ")"             : gen_dcc
syntax:max (priority := high) "(!Λ" gen_dcc+ ")"             : gen_dcc
scoped syntax:max (priority := high) "(Π" gen_dcc+ ")"       : gen_dcc
syntax "(∘" gen_dcc gen_dcc ")"                              : gen_dcc
syntax:30 ident                                              : gen_dcc
syntax "(" gen_dcc+ ")"                                      : gen_dcc
syntax:max "Sort" term                                       : gen_dcc
syntax:max "(?" gen_dcc ")"                                  : gen_dcc
syntax (priority := high) "(⟨,⟩" (noWs gen_dcc) gen_dcc* ")" : gen_dcc
syntax (priority := high) "(," (noWs gen_dcc) gen_dcc* ")"   : gen_dcc
scoped syntax "(:" gen_dcc+ ")"                              : gen_dcc

declare_syntax_cat gen_dcc_loc

syntax "?"   : gen_dcc_loc
syntax "."   : gen_dcc_loc
syntax term  : gen_dcc_loc

scoped syntax "(→" gen_dcc+ ")" : gen_dcc

scoped syntax "(×" gen_dcc+ ")"           : gen_dcc
scoped syntax "(Copy" gen_dcc+ ")"        : gen_dcc
-- (→.apply A B) (, f x) = f x, where f is an arrow
scoped syntax "(→.apply" gen_dcc+ ")"       : gen_dcc

end Dsl

open Dsl in
syntax "DCC" "[" gen_dcc_loc "]"  gen_dcc : term

open Dsl in
def field (in_ty : Lean.TSyntax `gen_dcc_loc) (fld : String) : Lean.MacroM (Lean.TSyntax `term) := do
  match in_ty with
  | `(gen_dcc_loc| ?) => return Lean.mkIdent (Lean.Name.str ``Expr fld).eraseMacroScopes
  | `(gen_dcc_loc| .) => return Lean.mkIdent (Lean.Name.mkSimple fld).eraseMacroScopes
  /-| `(gen_dcc_loc| $idt:ident) =>
    let nm := (idt.getId ++ Lean.Name.mkSimple fld).eraseMacroScopes
    return Lean.mkIdent nm-/
  | `(gen_dcc_loc| $_tm:term) =>
    let idt := Lean.mkIdent (Lean.Name.str ``Expr fld).eraseMacroScopes
    `(term| $idt)
  | s => Lean.Macro.throwErrorAt in_ty s!"this is not a DCC-like: {s}"

open Dsl in
open Lean.Syntax in macro_rules
  | `(DCC[$ty:gen_dcc_loc] (Eval $α:gen_dcc $β:gen_dcc $x:gen_dcc)) => return mkApp (← field ty "eval") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] const($tm:term))                          =>
    return mkApp (← field ty "const") #[← `($tm:term)]
  | `(DCC[$ty:gen_dcc_loc] 𝟙)                                        => field ty "top"
  | `(DCC[$ty:gen_dcc_loc] ⊤)                                        => field ty "top"
  | `(DCC[$ty:gen_dcc_loc] ⊥)                                        => field ty "bot"
  | `(DCC[$ty:gen_dcc_loc] Bool)                                        => field ty "bool"
  | `(DCC[$ty:gen_dcc_loc] 𝟙₂)                                        => field ty "true"
  | `(DCC[$ty:gen_dcc_loc] True)                                        => field ty "true"
  | `(DCC[$ty:gen_dcc_loc] 𝟘₂)                                        => field ty "false"
  | `(DCC[$ty:gen_dcc_loc] 𝟚)                                        => field ty "bool"
  | `(DCC[$ty:gen_dcc_loc] 𝟘)                                        => field ty "bot"
  | `(DCC[$ty:gen_dcc_loc] ∗)                                        => field ty "tintro"
  | `(DCC[$ty:gen_dcc_loc] (: $A:gen_dcc $x:gen_dcc)) => do
    return mkApp (← field ty "hint") #[← `(DCC[$ty:gen_dcc_loc] $A), ← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (Subst $A:gen_dcc $x:gen_dcc))                 => do
    return mkApp (← field ty "subst") #[← `(DCC[$ty:gen_dcc_loc] $A), ← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (Subst $A:gen_dcc $B:gen_dcc $x:gen_dcc))                 => do
    return mkApp (← field ty "subst₂") #[← `(DCC[$ty:gen_dcc_loc] $A), ← `(DCC[$ty:gen_dcc_loc] $B), ← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (=$A:gen_dcc $x:gen_dcc $y:gen_dcc))                 => do
    return mkApp (← field ty "eq") #[← `(DCC[$ty:gen_dcc_loc] $A), ← `(DCC[$ty:gen_dcc_loc] $x), ← `(DCC[$ty:gen_dcc_loc] $y)]
  | `(DCC[$ty:gen_dcc_loc] (W $B:gen_dcc $C:gen_dcc)) => do
    return mkApp (← field ty "w") #[← `(DCC[$ty] $B), ← `(DCC[$ty] $C)]
  | `(DCC[$ty:gen_dcc_loc] (W.Sup $B:gen_dcc $C:gen_dcc)) => do
    return mkApp (← field ty "w_sup") #[← `(DCC[$ty] $B), ← `(DCC[$ty] $C)]
  | `(DCC[$ty:gen_dcc_loc] (W.Rec $B:gen_dcc $C:gen_dcc $motive:gen_dcc)) => do
    return mkApp (← field ty "ind_w") #[← `(DCC[$ty] $B), ← `(DCC[$ty] $C), ← `(DCC[$ty] $motive)]
  | `(DCC[$ty:gen_dcc_loc] (=.Rec $B:gen_dcc $C:gen_dcc $case_refl:gen_dcc)) => do
    return mkApp (← field ty "ind_eq") #[← `(DCC[$ty:gen_dcc_loc] $B), ← `(DCC[$ty:gen_dcc_loc] $C), ← `(DCC[$ty] $case_refl)]
  | `(DCC[$ty:gen_dcc_loc] (𝟚.Rec $motive:gen_dcc $case_true:gen_dcc $case_false:gen_dcc)) => do
    return mkApp (← field ty "ind_bool") #[← `(DCC[$ty:gen_dcc_loc] $motive), ← `(DCC[$ty:gen_dcc_loc] $case_true),  ← `(DCC[$ty:gen_dcc_loc] $case_false)]
  | `(DCC[$ty:gen_dcc_loc] (Bool.Rec $motive:gen_dcc $case_true:gen_dcc $case_false:gen_dcc)) => do
    return mkApp (← field ty "ind_bool") #[← `(DCC[$ty:gen_dcc_loc] $motive), ← `(DCC[$ty:gen_dcc_loc] $case_true),  ← `(DCC[$ty:gen_dcc_loc] $case_false)]
  | `(DCC[$ty:gen_dcc_loc] (𝟘.Rec $motive:gen_dcc)) => do
    return mkApp (← field ty "ind_bot") #[← `(DCC[$ty:gen_dcc_loc] $motive)]
  | `(DCC[$ty:gen_dcc_loc] (⊥.Rec $motive:gen_dcc)) => do
    return mkApp (← field ty "ind_bot") #[← `(DCC[$ty:gen_dcc_loc] $motive)]
  | `(DCC[$ty:gen_dcc_loc] (!$x:gen_dcc))                  => do
    return mkApp (← field ty "bang") #[← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (&$x:gen_dcc))                  => do
    return mkApp (← field ty "box") #[← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (*$α:gen_dcc))                  => do
    return mkApp (← field ty "unbox") #[← `(DCC[$ty:gen_dcc_loc] $α)]
  | `(DCC[$ty:gen_dcc_loc] (Eql$f_α:gen_dcc))                        => do
    return mkApp (← field ty "eql") #[← `(DCC[$ty:gen_dcc_loc] $f_α)]
  | `(DCC[$ty:gen_dcc_loc] (=' $f_α:gen_dcc))                        => do
    return mkApp (← field ty "eq_mk") #[← `(DCC[$ty:gen_dcc_loc] $f_α)]
  | `(DCC[$ty:gen_dcc_loc] (Refl$f_α:gen_dcc))                       => do
    return mkApp (← field ty "refl") #[← `(DCC[$ty:gen_dcc_loc] $f_α)]
  | `(DCC[$ty:gen_dcc_loc] ($f:gen_dcc $x:gen_dcc))                  => do
    return mkApp (← field ty "app") #[← `(DCC[$ty:gen_dcc_loc] $f:gen_dcc), ← `(DCC[$ty:gen_dcc_loc] $x:gen_dcc)]
  | `(DCC[$ty:gen_dcc_loc] ($f:gen_dcc $x:gen_dcc $xs:gen_dcc*))     =>
    `(DCC[$ty:gen_dcc_loc] (($f:gen_dcc $x:gen_dcc) $xs:gen_dcc*))
  | `(DCC[$ty:gen_dcc_loc] (`$β:gen_dcc $x:gen_dcc))                => do
    return mkApp (← field ty "quot") #[← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (Λ$α:gen_dcc $β:gen_dcc $e:gen_dcc))    => do
    return mkApp (← field ty "curr") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $e)]
  | `(DCC[$ty:gen_dcc_loc] (!<> $x:gen_dcc))    => do
    return mkApp (← field ty "map") #[← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] ($<> $x:gen_dcc))    => do
    return mkApp (← field ty "fmap") #[← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (!Λ $α:gen_dcc $β:gen_dcc $e:gen_dcc))    => do
    return mkApp (← field ty "curr'") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $e)]
  | `(DCC[$ty:gen_dcc_loc] (Π$α:gen_dcc $β:gen_dcc))                => do
    return mkApp (← field ty "pi") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $β)]
  | `(DCC[$ty:gen_dcc_loc] (⟨,⟩$β:gen_dcc $x:gen_dcc $y:gen_dcc))     => do
    return mkApp (← field ty "pair") #[← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $x), ← `(DCC[$ty:gen_dcc_loc] $y)]
  | `(DCC[$ty:gen_dcc_loc] (,$β:gen_dcc $x $y))                     => do
    return mkApp (← field ty "mkc") #[← `(DCC[$ty:gen_dcc_loc] $β), ← `(DCC[$ty:gen_dcc_loc] $x), ← `(DCC[$ty:gen_dcc_loc] $y)]
  | `(DCC[$ty:gen_dcc_loc] Sort $m:term)                             => do
    return mkApp (← field ty "sort") #[m]
  | `(DCC[$ty:gen_dcc_loc] (? $x:gen_dcc))                             => do
    return mkApp (← field ty "hole_ty") #[← `(DCC[$ty:gen_dcc_loc] $x)]
  | `(DCC[$ty:gen_dcc_loc] (hole $m:term))                             => do
    return mkApp (← field ty "hole") #[m]
  | `(DCC[$ty:gen_dcc_loc] (Σ$α:gen_dcc $β:gen_dcc))                => do
    return mkApp (← field ty "sigma") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $β)]
  | `(DCC[$ty:gen_dcc_loc] (Σ' $α:gen_dcc $b:gen_dcc))                => do
    return mkApp (← field ty "sigma'") #[← `(DCC[$ty:gen_dcc_loc] $α), ← `(DCC[$ty:gen_dcc_loc] $b)]
  | `(DCC[$ty:gen_dcc_loc] (Fst $β:gen_dcc))                         => do
    return mkApp (← field ty "fstc") #[← `(DCC[$ty:gen_dcc_loc] $β)]
  | `(DCC[$ty:gen_dcc_loc] (Swap $B:gen_dcc $C:gen_dcc)) => do
    return mkApp (← field ty "swap") #[← `(DCC[$ty:gen_dcc_loc] $B), ← `(DCC[$ty:gen_dcc_loc] $C)]
  | `(DCC[$ty:gen_dcc_loc] (Snd $β:gen_dcc))                         => do
    return mkApp (← field ty "sndc") #[← `(DCC[$ty:gen_dcc_loc] $β)]
  | `(DCC[$ty:gen_dcc_loc] (Id $α:gen_dcc))                           => do
    return mkApp (← field ty "id") #[← `(DCC[$ty:gen_dcc_loc] $α)]
  | `(DCC[$ty:gen_dcc_loc] (∘ $f:gen_dcc $g:gen_dcc))                  => do
    return mkApp (← field ty "comp") #[← `(DCC[$ty:gen_dcc_loc] $f:gen_dcc), ← `(DCC[$ty:gen_dcc_loc] $g:gen_dcc)]
  | `(DCC[$_ty:gen_dcc_loc] #($t:term))                              => `($t)
  | `(DCC[$_ty:gen_dcc_loc] $idt:ident)                              => `($idt:term)
  | `(DCC[$ty:gen_dcc_loc] ($t:gen_dcc))                             => `(DCC[$ty:gen_dcc_loc] $t)
  | `(DCC[$ty:gen_dcc_loc] (Λ' $A:gen_dcc $B:gen_dcc $x:gen_dcc)) => `(DCC[$ty:gen_dcc_loc] (Λ $A (`$A $B) $x))
  | `(DCC[$ty:gen_dcc_loc] (Eval' $A:gen_dcc $B:gen_dcc $x:gen_dcc)) => `(DCC[$ty:gen_dcc_loc] (Eval $A (`$A $B) $x))

open Dsl in
macro_rules
  | `(DCC[$ty:gen_dcc_loc] (→ (:$α:gen_dcc $A) $β:gen_dcc)) =>
    `(DCC[$ty:gen_dcc_loc] ((Π (Id $A) (`$A (`$α $β))) $α))
  | `(DCC[$ty:gen_dcc_loc] (→ (: Sort $m) $β:gen_dcc)) =>
    `(DCC[$ty:gen_dcc_loc] (Λ Sort $m (Id Sort $m) (`(Σ (Sort $m) (Id Sort $m)) $β)))
  | `(DCC[$ty:gen_dcc_loc] (→ $A:gen_dcc $B:gen_dcc)) => `(DCC[$ty] ((Π (`𝟙 $A) (`𝟙 (`$A $B))) ∗))

open Dsl in
syntax "gen_dsl" str "for" term  : command
open Dsl in
syntax "gen_dsl" str "for" "?"   : command

open Dsl in
macro_rules
  | `(gen_dsl $pre:str for ?) =>
    `(command| macro $pre:str exp:gen_dcc : term => `(DCC[?] $$exp))
  | `(gen_dsl $pre:str for $ty:ident) =>
    `(command| macro $pre:str exp:gen_dcc : term => `(DCC[$ty:ident] $$exp))
  | `(gen_dsl $pre:str for $ty:term) =>
    `(command| macro $pre:str exp:gen_dcc : term => `(DCC[$ty:term] $$exp))

open Dsl in
gen_dsl "DCC" for Unit
open Dsl in
gen_dsl "DCC?" for ?

#eval (DCC Sort 0)

def runDcc : Lean.Syntax → Lean.MacroM Lean.Syntax
  | `(gen_dcc| $e:gen_dcc) => `(DCC $e:gen_dcc)

/-
(× A B) := (Σ (`A B))
-/
open Dsl in
abbrev Expr.Prod (A B : Expr) : Expr :=
  (DCC? (Σ A (`A B)))

open Dsl in
macro_rules
  | `(DCC[$loc] (× $A:gen_dcc $B:gen_dcc)) => `(Expr.Prod (DCC[$loc] $A) (DCC[$loc] $B))
  -- (Reassoc A B C) (, x (, y z)) = (, y (, z x))
  | `(DCC[$ty] (Reassoc $A:gen_dcc $B:gen_dcc $C:gen_dcc)) => `(DCC[$ty]
    (∘ (Assoc $B $C $A)
       (Swap $A (× $B $C))))
  | `(DCC[$ty] (→.apply (: $A:gen_dcc $τ_A:gen_dcc) $B:gen_dcc)) => `(DCC[$ty]
    (Eval (→ (: $A $τ_A) $B)
          (`(→ (: $A $τ_A) $B) $A)
          (Id (→ (: $A $τ_A) $B))))
