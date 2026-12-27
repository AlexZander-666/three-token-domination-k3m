import Token47.Statement
import Token47.PackValid
import Token47.PullValid

/- A separate target in the original graph, with no reference to an auxiliary layer. -/
namespace ThreeTokens
open Finset

def Claim : Prop :=
  ∀ m : ℕ, 3 ≤ m →
  IsLeast {n : ℕ | ∃ D : Finset (Finset (Fin 3 ⊕ Fin m)),
    (∀ u ∈ D, u.card = 3) ∧
    (∀ u : Finset (Fin 3 ⊕ Fin m), u.card = 3 →
      u ∈ D ∨ ∃ v ∈ D, ∃ i : Fin 3, ∃ j : Fin m,
        symmDiff u v = {Sum.inl i, Sum.inr j}) ∧ D.card = n}
    (if m = 3 then 2 else if m = 4 then 5 else if m = 5 then 8 else (m+1)^2 / 4)

example : Claim := Token47.minimum
end ThreeTokens
