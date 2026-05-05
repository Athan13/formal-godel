/-
This file presents a formalisation of the proof originally by Gödel for his first
incompleteness theorem.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic

/-
# Section 2.1: Definitions

`PM` here stands for *Principia Mathematica*, the basis for Godel's axiomiatisation.

## Variables
Define variables of type 1, type 2, e.t.c. as types. Note that this is zero-indexed,
while Godel's definition is one-indexed.
-/

abbrev PMType (n : Nat) : Type :=
  match n with
  | 0 => Nat
  | (n + 1) => Set (PMType n)

def example0 : PMType 0  := 1
def example1 : PMType 1  := {1, 2}
def example2 : PMType 2  := {{1}, {1, 2}}
def example_evens : PMType 1 := fun n ↦ n % 2 = 0

/-
## Basic Signs

In principle, PMNat.Val is defined as combinations of zero and successor functions, but
here we simplify.
-/
inductive PMNat : ℕ → Type where
| Val (x : ℕ) : PMNat 0
-- `v` has type `PMType n`
| Var {n : ℕ} (v : String) : PMNat n

instance : OfNat (PMNat 0) n where
  ofNat := PMNat.Val n

inductive PMTerm : Type where
| Eq  (n : ℕ) (x₁ x₂ : PMNat n)
| In  (n : ℕ) (x₁ : PMNat n) (x₂ : PMNat (n + 1)) -- x₁ ∈ x₂
| Not (t : PMTerm)
| Or  (t₁ t₂ : PMTerm)
-- `∀ (v : PMType n), t`
| Forall (n : ℕ) (v : String) (t : PMTerm)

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
def PMTerm.Subst (t : PMTerm) (m : Nat) (u : String) (x : PMNat m) : PMTerm :=
  match t with
  | Eq n (.Var v₁) (.Var v₂) =>
    if h : m = n then (
      PMTerm.Eq n
        (if u = v₁ then (h ▸ x) else (PMNat.Var v₁))
        (if u = v₂ then (h ▸ x) else (PMNat.Var v₂))
    ) else
      PMTerm.Eq n (.Var v₁) (.Var v₂)
  | Eq n (.Var v) n₂ => PMTerm.Eq n (
      if h : m = n ∧ u = v
      then (h.left ▸ x)
      else (PMNat.Var v)
    ) n₂
  | Eq n n₁ (.Var v) => PMTerm.Eq n n₁ (
      if h : m = n ∧ u = v
      then (h.left ▸ x)
      else (PMNat.Var v)
    )
  | Eq n n₁ n₂ => PMTerm.Eq n n₁ n₂
  | In n (.Var v) x₂ =>
    if h : m = n ∧ u = v
    then (In n (h.left ▸ x) x₂)
    else (In n (.Var v) x₂)
  | In n x₁ (.Var v) =>
    if h : m = (n + 1) ∧ u = v
    then (In n x₁ (h.left ▸ x))
    else (In n x₁ (.Var v))
  | In n x₁ x₂ => In n x₁ x₂
  | Not t => PMTerm.Subst t m u x
  | Or t₁ t₂ => PMTerm.Or (PMTerm.Subst t₁ m u x) (PMTerm.Subst t₂ m u x)
  | Forall n v t => PMTerm.Forall n v (PMTerm.Subst t m u x)


inductive PMFormula : Type where
| Formula (free_vars : List (ℕ × String)) (t : PMTerm)

/-
## Axioms

`ImmediateConsequence p q` means that `p → q`.
The Peano axioms are taken care of by definition of `PMNat`.
Likewise, the reducibility axiom is taken care of by the definition of PMType (it is
possible to define a set of type `n + 1` based on a predicate on variables of type `n`).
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
  | forall_subst n v t (c : PMNat n) :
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
  -- Syllogism
  | syllog (t₁ t₂ t₃ : PMTerm) (h₁ : ImmediateConsequence t₁ t₂) (h₂ : ImmediateConsequence t₂ t₃) :
    ImmediateConsequence t₁ t₃

/-
# Godel Numbers
-/

def Φ : PMTerm → ℕ := fun t ↦ match t with
| _ => 1

theorem Φ_bijective : Function.Bijective Φ := by
  sorry

/-
# Primitive Recursion
-/

inductive PrimitiveRecursive (n : ℕ) (φ : Vector ℕ (n + 1) → ℕ) : Prop
| Rec
    (ψ : Vector ℕ n → ℕ)
    (μ : Vector ℕ (n + 2) → ℕ)
    -- Base case: φ(0, v₂, v₃, ..., v_n) = ψ(v₂, v₃, ..., v_n)
    (h_base : ∀ (v : Vector ℕ n),
      let cons := fun (x : ℕ) (v : Vector ℕ n) ↦ Nat.add_comm n 1 ▸ (Vector.singleton x).append v
      φ (cons 0 v) = ψ v
    )
    -- Base case must be id, constant function, or successor function.
    (h_base' :
      (∃ m, ∀ v, ψ v = m)
      ∨ (∃ m : Fin n, ∀ v, ψ v = v.get m)
      ∨ (∃ m : Fin n, ∀ v, ψ v = 1 + v.get m))
    -- Recursive case: φ(k + 1, v₂, v₃, ..., v_n) = μ(k, φ(k, v₂, v₃, ...), v₂, v₃, ...)
    (h_rec : ∀ (k : ℕ) (v : Vector ℕ n),
      let cons := fun (x : ℕ) (v : Vector ℕ n) ↦ Nat.add_comm n 1 ▸ (Vector.singleton x).append v
      let cons' := fun (x : ℕ) (v : Vector ℕ (n + 1)) ↦ Nat.add_comm (n + 1) 1 ▸ (Vector.singleton x).append v
      φ (cons (k + 1) v) = μ (cons' k (cons (φ (cons k v)) v))
    )
  : PrimitiveRecursive n φ

def vec_add : (Vector ℕ 2) → ℕ :=
  fun v ↦ v.get 1 + v.get 2

lemma prim_rec_vec_add : PrimitiveRecursive 1 vec_add := by
  constructor
  case ψ => exact fun v => v.get 0
  case μ => exact fun v => 1 + v.get 1
  case h_base =>
    intro v
    simp_all [vec_add, Vector.get, Vector.append]
  case h_base' =>
    right
    left
    use 0
    simp
  case h_rec =>
    intro k v
    simp_all [vec_add, Vector.get, Vector.append]
    omega
