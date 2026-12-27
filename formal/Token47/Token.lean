import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Token adjacency and the precise statement of problem 47. -/
open Finset
namespace Token47

abbrev Left := Fin 3
abbrev Cell (Y : Type) := Finset (Left ⊕ Y)

variable {Y : Type} [DecidableEq Y]

/-- The symmetric difference is the set of endpoints of a single cross edge. -/
def Adj (p q : Cell Y) : Prop :=
  ∃ i : Left, ∃ y : Y, symmDiff p q = {Sum.inl i, Sum.inr y}

/-- All selected cells are three-sets. Domination uses the closed neighborhood. -/
def Dominates (D : Finset (Cell Y)) : Prop :=
  (∀ q ∈ D, q.card = 3) ∧
  ∀ p : Cell Y, p.card = 3 → p ∈ D ∨ ∃ q ∈ D, Adj p q

/-- The claimed minimum, including the three exceptions. -/
def answer (m : ℕ) : ℕ :=
  if m = 3 then 2 else if m = 4 then 5 else if m = 5 then 8 else (m+1)^2 / 4

/-- A statement about all unordered three-sets, without a layer hypothesis. -/
def Exact (m : ℕ) : Prop :=
  (∃ D : Finset (Cell (Fin m)), Dominates D ∧ D.card = answer m) ∧
    ∀ D : Finset (Cell (Fin m)), Dominates D → answer m ≤ D.card

def P (n : ℕ) := n*(n-1)/2
def M (n : ℕ) := n*n/4
def K (n : ℕ) := if n % 2 = 0 then n+2 else n

end Token47
