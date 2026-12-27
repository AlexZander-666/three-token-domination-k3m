import Token47.Ledger

/-! The reduction from all orders eight and up to at most nine zero points. -/
namespace Token47
variable {m z b c d u r h a t : ℕ}

theorem sqMod (m : ℕ) : m*m%4 = m%2 := by
    have eq : m*m = (2*(m/2)+m%2)^2 := by rw [Nat.div_add_mod, sq]
    rw [eq]
    rcases (show m%2=0 ∨ m%2=1 by omega) with hh|hh <;>
      rw [hh] <;> ring_nf <;> omega

theorem answer_add_M (hm : 6 ≤ m) : answer m + M m = P m + m := by
  have e : m*(m-1) + m = m*m := by
    rw [← Nat.mul_succ, show (m-1).succ = m by omega]
  have f : (m+1)^2 = m*m+2*m+1 := by ring
  have g := sqMod m
  simp only [answer, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 4 by omega),
    if_neg (show m ≠ 5 by omega), M, P]
  omega

theorem cutM (hz : z ≤ m) : 2*M (m-z)+2*M z+z*(m-z) ≤ 2*M m := by
  have hmod := sqMod m
  unfold M
  have e : (m-z)*(m-z)+z*z+2*(z*(m-z)) = m*m := by
    calc
      _ = ((m-z)+z)*((m-z)+z) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hz]
  omega

theorem bigTriangle (hm : 8 ≤ m) (L : Ledger m z b c d u r h a t) :
    3*h ≤ t + 3*M m := by
  have hk : 9 ≤ K m := by unfold K; split <;> omega
  by_cases hle : h ≤ M m
  · omega
  have hl := L.bound
  have hz : 9*(h-M m) ≤ 3*t := by
    have z' := Nat.mul_le_mul_right (h-M m) hk
    rw [Nat.mul_sub, Nat.mul_sub] at z'
    omega
  omega


theorem twoP (m : ℕ) : 2 * P m + m = m*m := by
  rcases m with _ | k
  · rfl
  · have hg := sqMod (k+1)
    have e : (k+1)*(k+1-1) + (k+1) = (k+1)*(k+1) := by
      rw [← Nat.mul_succ, show (k+1-1).succ = k+1 by omega]
    unfold P
    omega

set_option maxHeartbeats 4000000 in
theorem large (L : Ledger m z b c d u r h a t) (hm : 8 ≤ m) :
    answer m + h + z ≤ P m + m + d + r + b + c := by
  by_contra bad
  have hc := answer_add_M (m:=m) (by omega)
  have hg := bigTriangle hm L
  have hk := cutM L.zle
  have hu := L.ule
  have ht := L.force
  have hp := L.pair
  have hz : z ≤ 9 := by
    have he := twoP z
    have h1 : z*z + 9 ≤ 10*z := by omega
    nlinarith
  have hpos : 1 ≤ z := by omega
  have ha := L.ale
  have hf := L.nonEdge
  have hi := L.inside
  have hx := L.cut
  have hl := L.localCount
  unfold M at hg hc
  clear L
  interval_cases z <;> norm_num [K,M,P] at ha hf hi hx hk hl hp <;> first | omega | grind

theorem ledgerLower (L : Ledger m z b c d u r h a t) (hm : 3 ≤ m) :
    answer m + h + z ≤ P m + m + d + r + b + c := by
  rcases le_or_gt m 7 with h₁|h₁
  · exact small L hm h₁
  · exact large L h₁

end Token47
