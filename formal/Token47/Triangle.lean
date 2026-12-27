import Token47.Neighbour
import Token47.Large
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An integer supersaturation inequality, with the seven-point correction. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] {V : Finset Y} {E : Finset (Finset Y)}

lemma degreeTotal (hE : E ⊆ pairs V) : ∑ v ∈ V, deg E v = 2*E.card :=
  degSum (fun _ he ↦ mem_pairs.mp (hE he))

lemma squareUpper (hE : E ⊆ pairs V) :
    ∑ v ∈ V, deg E v * deg E v ≤ 3*(triangles V E).card + V.card*E.card := by
  rw [inV (F:=E) (V:=V) (fun _ he ↦ (mem_pairs.mp (hE he)).1) (deg E)]
  calc
    _ ≤ ∑ e ∈ E, (codeg (triangles V E) e + V.card) :=
      sum_le_sum (fun _ he ↦ edgeLower hE he)
    _ = _ := by rw [sum_add_distrib,triangleSum hE]; simp [Nat.mul_comm]

theorem pointSquare (q g : ℕ) : (2*q+1)*g ≤ g*g + q*(q+1) := by
  rcases le_or_gt g q with h|h
  · nlinarith [Nat.mul_le_mul h (show g ≤ q+1 by omega)]
  · nlinarith [Nat.mul_le_mul (show q+1 ≤ g by omega) (show q ≤ g by omega)]

lemma squareLower (hE : E ⊆ pairs V) (q : ℕ) :
    (2*q+1)*(2*E.card) ≤
      (∑ v ∈ V, deg E v * deg E v) + V.card*(q*(q+1)) := by
  have l := sum_le_sum (s:=V) (fun v _ ↦ pointSquare q (deg E v))
  rw [← mul_sum,degreeTotal hE,sum_add_distrib] at l
  simpa using l

lemma Kidentity (n : ℕ) :
    K n + n = 2*(2*(n/2)+1) ∧ K n * M n = n*(n/2*(n/2+1)) := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with he|he
  · have eq : M n = n/2*(n/2) := by
      have e : n*n = 4*(n/2*(n/2)) := by
        calc
          _ = 2*(n/2)*(2*(n/2)) := by conv_lhs => rw [show n=2*(n/2) by omega]
          _ = _ := by ring
      unfold M; omega
    rw [K,if_pos he,eq]
    constructor
    · omega
    · generalize h : n/2=q
      rw [show n = 2*q by omega]; ring
  · have eq : M n = n/2*(n/2+1) := by
      have e : n*n = 4*(n/2*(n/2+1))+1 := by
        calc
          _ = (2*(n/2)+1)*(2*(n/2)+1) := by
            conv_lhs => rw [show n=2*(n/2)+1 by omega]
          _ = _ := by ring
      unfold M; omega
    rw [K,if_neg (show n%2 ≠ 0 by omega),eq]
    omega

theorem trianglesBound (hE : E ⊆ pairs V) :
    K V.card * E.card ≤ 3*(triangles V E).card + K V.card*M V.card := by
  have l := (squareLower hE (V.card/2)).trans
    (Nat.add_le_add_right (squareUpper hE) _)
  obtain ⟨h₁,h₂⟩ := Kidentity V.card
  have h := congrArg (fun x ↦ x * E.card) h₁
  rw [h₂]
  nlinarith

theorem weakBound (hE : E ⊆ pairs V) :
    E.card ≤ M V.card + (triangles V E).card := by
  have h := trianglesBound hE
  by_cases h1 : V.card ≤ 1
  · have e := card_le_card hE
    rw [sizePairs, P, show V.card - 1 = 0 by omega, Nat.mul_zero] at e
    omega
  have hk : 3 ≤ K V.card := by unfold K; split <;> omega
  by_contra bad
  have h' := Nat.mul_le_mul_left (K V.card)
    (show M V.card + (triangles V E).card + 1 ≤ E.card by omega)
  rw [Nat.mul_add, Nat.mul_add,Nat.mul_one] at h'
  have h'' := Nat.mul_le_mul_right (triangles V E).card hk
  omega

end Token47
