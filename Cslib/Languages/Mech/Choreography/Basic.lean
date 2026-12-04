/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Choreography

A choreography defines the collective behaviour of a system of communicating participants
(processes) [Montesi2023].

The symbolic LTS records expressions in transition labels and allows independent actions to
execute out of order. It follows the global symbolic semantics of [Acclavio2026].

## Limitations

Some notable features not yet included:
- General recursion (the current syntax supports only tail recursion).
- Choreographic choice (for barriers, first-come/first-served patterns, etc.).
- Asynchronous communication.

## References

* [Acclavio et al., *Choreographic Programming: a Semantic Approach*][Acclavio2026]
* [F. Montesi, *Introduction to Choreographies*][Montesi2023]
-/

@[expose] public section

namespace Cslib.Languages.Mech

section Syntax

/-! ## Syntax of choreographies -/

/-- Expressions for local computation. -/
inductive Expr (Var Val FunId : Type*) where
  /-- Read variable `x`. -/
  | var (x : Var)
  /-- Value `v`. -/
  | val (v : Val)
  /-- Call function `f` with arguments `args`. -/
  | call (f : FunId) (args : List (Expr Var Val FunId))

/-- Utility instance to write variables directly as expressions. -/
instance : Coe Var (Expr Var Val FunId) where
  coe x := .var x

/-- Utility instance to write values directly as expressions. -/
instance : Coe Val (Expr Var Val FunId) where
  coe v := .val v

/-- Choreographic prefix. -/
inductive Prefix (Pid Var Val FunId SelLabel : Type*) where
  /-- `p` assigns `x` the value computed from `e`. -/
  | assign (p : Pid) (x : Var) (e : Expr Var Val FunId)
  /-- `p` communicates the evaluation of `e` to `q`, which stores it in its variable `x`. -/
  | com (p : Pid) (e : Expr Var Val FunId) (q : Pid) (x : Var)
  /-- `p` communicates the selection label (a static tag used to denote a choice) to `q`. -/
  | sel (p : Pid) (q : Pid) (l : SelLabel)

/-- Choreographies. -/
inductive Choreography (Pid Var Val FunId SelLabel ProcName : Type*) where
  /-- The terminated choreography. -/
  | nil
  /-- Do `prf` and continue as `c`. -/
  | pre (prf : Prefix Pid Var Val FunId SelLabel)
    (c : Choreography Pid Var Val FunId SelLabel ProcName)
  /-- Conditional: `p` evaluates `e` to choose between `c₁` and `c₂`. -/
  | cond (p : Pid) (e : Expr Var Val FunId)
    (c₁ c₂ : Choreography Pid Var Val FunId SelLabel ProcName)
  /-- Call the procedure `proc`. -/
  | call (proc : ProcName) (ps : List Pid)

instance : Zero (Choreography Pid Var Val FunId SelLabel ProcName) := ⟨.nil⟩

/-- Syntactic category for prefixes. -/
declare_syntax_cat mechPre

@[inherit_doc Prefix.assign]
scoped syntax term:max "." term "≔" term : mechPre

@[inherit_doc Prefix.com]
scoped syntax term:max "." term "⮕" term:max "." term : mechPre

@[inherit_doc Prefix.sel]
scoped syntax term:max "⮕" term:max "[" term "]" : mechPre

@[inherit_doc Prefix]
scoped syntax "`(MechPre|" mechPre ")" : term

scoped macro_rules
  | `(`(MechPre| $p:term . $x:term ≔ $e:term)) => `(Prefix.assign $p $x $e)
  | `(`(MechPre| $p:term . $e:term ⮕ $q:term . $x:term)) => `(Prefix.com $p $e $q $x)
  | `(`(MechPre| $p:term ⮕ $q:term [ $l:term ])) => `(Prefix.sel $p $q $l)

/-- Syntactic category for choreographies. -/
declare_syntax_cat mechChor

@[inherit_doc Choreography.nil]
scoped syntax num : mechChor

@[inherit_doc Choreography.pre]
scoped syntax mechPre "; " mechChor : mechChor

@[inherit_doc Choreography.cond]
scoped syntax "if" term:max "." term "then" mechChor "else" mechChor : mechChor

@[inherit_doc Choreography]
scoped syntax "`(Mech| " mechChor ")" : term

scoped macro_rules
  | `(`(Mech| 0)) => `(0)
  | `(`(Mech| $prf:mechPre; $pr:mechChor)) => `(Choreography.pre `(MechPre| $prf) `(Mech| $pr))
  | `(`(Mech| if $p:term . $e:term then $c₁:mechChor else $c₂:mechChor)) =>
    `(Choreography.cond $p $e `(Mech| $c₁) `(Mech| $c₂))

variable [DecidableEq Pid]

/-- Process names in a prefix. -/
def Prefix.pn : Prefix Pid Var Val FunId SelLabel → Finset Pid
  | assign p _ _ => {p}
  | com p _ q _ | sel p q _ => {p, q}

/-- Process names in a choreography. -/
def Choreography.pn : Choreography Pid Var Val FunId SelLabel ProcName → Finset Pid
  | 0 => ∅
  | pre prf c => prf.pn ∪ c.pn
  | cond p _ c₁ c₂ => {p} ∪ c₁.pn ∪ c₂.pn
  | call _ args => args.toFinset

end Syntax

section Semantics

/-! ## Symbolic semantics -/

/-- Procedure definitions resolve a name and its actual process identifiers to a body.
An undefined call is represented by `none`. -/
abbrev Choreography.Defs (Pid Var Val FunId SelLabel ProcName : Type*) :=
  ProcName → List Pid → Option (Choreography Pid Var Val FunId SelLabel ProcName)

/-- Symbolic actions of a choreography. -/
inductive Act (Pid Var Val FunId SelLabel : Type*) where
  /-- `p` assigns the result of `e` to `x`. -/
  | assign (p : Pid) (x : Var) (e : Expr Var Val FunId)
  /-- `p` sends the result of `e` to `q`, which stores it in `x`. -/
  | com (p : Pid) (e : Expr Var Val FunId) (q : Pid) (x : Var)
  /-- `p` sends the selection label `l` to `q`. -/
  | sel (p : Pid) (q : Pid) (l : SelLabel)
  /-- `p` takes the then-branch guarded by `e`. -/
  | condThen (p : Pid) (e : Expr Var Val FunId)
  /-- `p` takes the else-branch guarded by `e`. -/
  | condElse (p : Pid) (e : Expr Var Val FunId)

/-- The symbolic action of a prefix. -/
def Prefix.toAct : Prefix Pid Var Val FunId SelLabel → Act Pid Var Val FunId SelLabel
  | assign p x e => .assign p x e
  | com p e q x => .com p e q x
  | sel p q l => .sel p q l

variable [DecidableEq Pid]

/-- Process names involved in an action. -/
def Act.pn : Act Pid Var Val FunId SelLabel → Finset Pid
  | assign p _ _ | condThen p _ | condElse p _ => {p}
  | com p _ q _ | sel p q _ => {p, q}

/-- Symbolic transitions of choreographies. Use `Choreography.lts` to view these as an LTS. -/
inductive Choreography.Tr (defs : Choreography.Defs Pid Var Val FunId SelLabel ProcName) :
    Choreography Pid Var Val FunId SelLabel ProcName → Act Pid Var Val FunId SelLabel →
    Choreography Pid Var Val FunId SelLabel ProcName → Prop where
  /-- Execute a leading prefix. -/
  | pre : Tr defs (pre prf c) prf.toAct c
  /-- Symbolically take the then-branch. -/
  | condThen : Tr defs (cond p e c₁ c₂) (.condThen p e) c₁
  /-- Symbolically take the else-branch. -/
  | condElse : Tr defs (cond p e c₁ c₂) (.condElse p e) c₂
  /-- Take a transition of the resolved procedure body. -/
  | call (hdef : defs proc ps = some body) (htr : Tr defs body μ c) :
    Tr defs (call proc ps) μ c
  /-- Step in the continuation past a prefix with disjoint participants. -/
  | delay (htr : Tr defs c μ c') (hind : Disjoint prf.pn μ.pn) :
    Tr defs (pre prf c) μ (pre prf c')
  /-- Step in both branches before resolving a conditional if its guard process is uninvolved. -/
  | delayCond (hthen : Tr defs c₁ μ c₁') (helse : Tr defs c₂ μ c₂') (hind : p ∉ μ.pn) :
    Tr defs (cond p e c₁ c₂) μ (cond p e c₁' c₂')

/-- Symbolic LTS of choreographies. The default environment has no procedure definitions. -/
def Choreography.lts
    (defs : Choreography.Defs Pid Var Val FunId SelLabel ProcName := fun _ _ => none) :
    LTS (Choreography Pid Var Val FunId SelLabel ProcName) (Act Pid Var Val FunId SelLabel) :=
  ⟨Choreography.Tr defs⟩

end Semantics

end Cslib.Languages.Mech
