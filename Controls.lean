import Token47.Statement
import Mathlib.Data.Fintype.Sum

/-! Readback of the top-level type and tests performed in the original graph. -/
open Finset Token47

example (m : ℕ) (hm : 3 ≤ m) :
    IsLeast {n : ℕ | ∃ D : Finset (Finset (Fin 3 ⊕ Fin m)),
      (∀ p ∈ D, p.card = 3) ∧
      (∀ p : Finset (Fin 3 ⊕ Fin m), p.card = 3 →
        p ∈ D ∨ ∃ q ∈ D, ∃ i : Fin 3, ∃ v : Fin m,
          symmDiff p q = {Sum.inl i, Sum.inr v}) ∧ D.card = n}
      (if m = 3 then 2 else if m = 4 then 5 else if m = 5 then 8 else (m+1)^2 / 4) :=
  Token47.minimum m hm

-- Fix x₁x₂4 and vary the single left label of the other configuration.
example : Adj (two 2 (3 : Fin 4)) (one 0 {0,3}) := by
  unfold Adj
  decide +kernel

example : ¬ Adj (two 2 (3 : Fin 4)) (one 2 {0,3}) := by
  unfold Adj
  decide +kernel

-- Selecting just the shores works for closed domination at m=3.
example : Dominates ({three (Fin 3),zero univ} : Finset (Cell (Fin 3))) := by
  unfold Dominates Adj
  decide +kernel

-- For open domination the selected all-left cell has no selected neighbor.
example : ¬ ∃ q ∈ ({three (Fin 3),zero univ} : Finset (Cell (Fin 3))), Adj (three (Fin 3)) q := by
  unfold Adj
  decide +kernel

example : cost five = 8 := fiveCard
