/-
This file presents a formalisation of the proof originally by Gödel for his first
incompleteness theorem.
-/
import Mathlib.Data.Finset.Basic

/-
# Section 2.1: Definitions

`PM` here stands for *Principia Mathematica*, the basis for Godel's axiomiatisation.

## Variables
Define variables of type 1, type 2, e.t.c. as types. Note that this is zero-indexed,
while Godel's definition is one-indexed.
-/

abbrev PMVar (n : Nat) : Type :=
  match n with
  | 0 => Nat
  | (n + 1) => Set (PMVar n)

def example0 : PMVar 0  := 1
def example1 : PMVar 1  := {1, 2}
def example2 : PMVar 2  := {{1}, {1, 2}}
def example_evens : PMVar 1 := fun n ↦ n % 2 = 0

/-
## Basic Signs

In principle, PMNat.Val is defined as combinations of zero and successor functions, but
here we simplify.
-/
inductive PMNat (n : ℕ) : Type where
| Val (x : PMVar n)
-- `v` has type `PMVar n`
| Var (v : String)

instance : OfNat (PMNat 0) n where
  ofNat := PMNat.Val n

inductive PMTerm : Type where
| Eq  (n : ℕ) (x₁ x₂ : PMNat n)
| In  (n : ℕ) (x₁ : PMNat n) (x₂ : PMNat (n + 1)) -- x₁ ∈ x₂
| Not (t : PMTerm)
| Or  (t₁ t₂ : PMTerm)
-- `∀ (v : PMVar n), t`
| Forall (n : Nat) (v : String) (t : PMTerm)

@[simp]
def PMTerm.And (t₁ t₂ : PMTerm) : PMTerm :=
  PMTerm.Not (PMTerm.Or (PMTerm.Not t₁) (PMTerm.Not t₂))

@[simp]
def PMTerm.Exists (n : ℕ) (v : String) (t : PMTerm) :=
  PMTerm.Not (PMTerm.Forall n v (PMTerm.Not t))

@[simp]
def PMTerm.Implies (t₁ t₂ : PMTerm) : PMTerm :=
  PMTerm.Or (PMTerm.Not t₁) t₂

@[simp]
def PMTerm.Iff (t₁ t₂ : PMTerm) : PMTerm :=
  PMTerm.And (PMTerm.Implies t₁ t₂) (PMTerm.Implies t₂ t₁)

@[simp]
def PMTerm.Subst (t : PMTerm) (m : Nat) (u : String) (x : PMVar m) : PMTerm :=
  match t with
  | Eq n (.Var v₁) (.Var v₂) =>
    if h : m = n then (
      PMTerm.Eq n
        (if u = v₁ then (PMNat.Val (h ▸ x)) else (PMNat.Var v₁))
        (if u = v₂ then (PMNat.Val (h ▸ x)) else (PMNat.Var v₂))
    ) else
      PMTerm.Eq n (.Var v₁) (.Var v₂)
  | Eq n (.Var v) n₂ => PMTerm.Eq n (
      if h : m = n ∧ u = v
      then (PMNat.Val (h.left ▸ x))
      else (PMNat.Var v)
    ) n₂
  | Eq n n₁ (.Var v) => PMTerm.Eq n n₁ (
      if h : m = n ∧ u = v
      then (PMNat.Val (h.left ▸ x))
      else (PMNat.Var v)
    )
  | Eq n n₁ n₂ => PMTerm.Eq n n₁ n₂
  | In n (.Var v) x₂ =>
    if h : m = n ∧ u = v
    then (In n (PMNat.Val (h.left ▸ x)) x₂)
    else (In n (.Var v) x₂)
  | In n x₁ (.Var v) =>
    if h : m = (n + 1) ∧ u = v
    then (In n x₁ (PMNat.Val (h.left ▸ x)))
    else (In n x₁ (.Var v))
  | In n x₁ x₂ => In n x₁ x₂
  | Not t => PMTerm.Subst t m u x
  | Or t₁ t₂ => PMTerm.Or (PMTerm.Subst t₁ m u x) (PMTerm.Subst t₂ m u x)
  | Forall n v t => PMTerm.Forall n v (PMTerm.Subst t m u x)

/-
## Axioms

`ImmediateConsequence p q` means that `p → q`.
The Peano axioms are taken care of by definition of `PMNat`.
Likewise, the reducibility axiom is taken care of by the definition of PMVar (it is
possible to define a set based on a predicate).
-/

inductive ImmediateConsequence : PMTerm → PMTerm → Prop where
  -- Propositional axioms
  | or_idem t : ImmediateConsequence (PMTerm.Or t t) t
  | or_left t₁ t₂ : ImmediateConsequence t₁ (PMTerm.Or t₁ t₂)
  | or_comm t₁ t₂ : ImmediateConsequence (PMTerm.Or t₁ t₂) (PMTerm.Or t₂ t₁)
  | or_dist t₁ t₂ t₃ :
    ImmediateConsequence
      (PMTerm.Implies t₁ t₂)
      (PMTerm.Implies (PMTerm.Or t₃ t₁) (PMTerm.Or t₃ t₂))
  -- Quantor axioms
  | forall_subst n v t (c : PMVar n) :
    ImmediateConsequence
      (PMTerm.Forall n v t)
      (PMTerm.Subst t n v c)
  | forall_dist n v t₁ t₂ :
    ImmediateConsequence
      (PMTerm.Forall n v (PMTerm.Or t₁ t₂))
      (PMTerm.Or t₁ (PMTerm.Forall n v t₂))
  -- Set axiom
  | set_eq n (v : String) (x₂ y₂ : PMNat (n + 1)) :
    ImmediateConsequence
      (PMTerm.Forall n v (PMTerm.Iff (PMTerm.In n (PMNat.Var v) x₂) (PMTerm.In n (PMNat.Var v) y₂)))
      (PMTerm.Eq (n + 1) x₂ y₂)
