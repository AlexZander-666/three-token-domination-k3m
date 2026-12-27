import Token47.Exact
import Mathlib.Order.Bounds.Defs

/-! Expanded problem statement, with the even and odd branches made explicit. -/
open Finset
namespace Token47

/-- The minimum is expressed with the original symmetric difference predicate. -/
theorem minimum (m : ℕ) (hm : 3 ≤ m) :
    IsLeast {n : ℕ | ∃ D : Finset (Finset (Fin 3 ⊕ Fin m)),
      (∀ p ∈ D, p.card = 3) ∧
      (∀ p : Finset (Fin 3 ⊕ Fin m), p.card = 3 →
        p ∈ D ∨ ∃ q ∈ D, ∃ i : Fin 3, ∃ v : Fin m,
          symmDiff p q = {Sum.inl i, Sum.inr v}) ∧ D.card = n}
      (if m = 3 then 2 else if m = 4 then 5 else if m = 5 then 8 else (m+1)^2 / 4) := by
  obtain ⟨⟨D,hd,hc⟩,hmin⟩ := exact_all m hm
  refine ⟨⟨D,hd.1,hd.2,hc⟩,?_⟩
  rintro n ⟨T,ht,hp,rfl⟩
  exact hmin T ⟨ht,hp⟩

theorem even_value (q : ℕ) (hq : 3 ≤ q) : answer (2*q) = q*(q+1) := by
  simp only [answer, if_neg (show 2*q ≠ 3 by omega), if_neg (show 2*q ≠ 4 by omega),
    if_neg (show 2*q ≠ 5 by omega)]
  rw [show (2*q+1)^2 = 4*(q*(q+1))+1 by ring]
  omega

theorem odd_value (q : ℕ) (hq : 3 ≤ q) : answer (2*q+1) = (q+1)^2 := by
  simp only [answer, if_neg (show 2*q+1 ≠ 3 by omega), if_neg (show 2*q+1 ≠ 4 by omega),
    if_neg (show 2*q+1 ≠ 5 by omega)]
  rw [show (2*q+1+1)^2 = 4*(q+1)^2 by ring]
  omega

theorem exceptions : answer 3 = 2 ∧ answer 4 = 5 ∧ answer 5 = 8 := by decide
end Token47
