import Token47.Token

/-! Numerical consequences of the layer counts. b counts actual excess left pairs. -/
namespace Token47

/-- h counts missing pairs, t their triangles, a and u the edges and chosen triples inside Z. -/
structure Ledger (m z b c d u r h a t : ℕ) : Prop where
  zle : z ≤ m
  hle : h ≤ P m
  cle : c ≤ 1
  allZ : z = m → c = 1
  ule : u ≤ d
  force : t ≤ d
  bound : K m * h ≤ 3*t + K m * M m
  strict7 : m = 7 → h = 14 → 6 ≤ t
  inside : K z * a ≤ 3*u + K z * M z
  ale : a ≤ P z
  pair : 2*P z ≤ 2*d + 4*u + r
  nonEdge : 2*P z + 6*t ≤ 2*a + 6*d + r
  cut : h + 2*u ≤ a + M (m-z) + z*b + 2*d
  mixed : c = 0 → a+h ≤ z*(m-3) + 2*r + P (m-z)
  localCount : r = 0 → z*((z+u-d)/2) ≤ 3*u
  six : m = 6 → z = 4 → b = 0 → h = 10 → d = 4 → u = 1 → r = 0 → a = 3 → False
  seven : m = 7 → z = 5 → b = 1 → h = 13 → d = 4 → u = 4 → 7 ≤ a → a ≤ 8 → False

variable {m z b c d u r h a t : ℕ}

/- Fixed small orders, including the strict seven-point estimate. -/
set_option maxHeartbeats 12000000 in
theorem small (L : Ledger m z b c d u r h a t) (lo : 3 ≤ m) (hi : m ≤ 7) :
    answer m + h + z ≤ P m + m + d + r + b + c := by
  obtain ⟨hz, hh, hc, hall, hu, ht, hb, hs, hiZ, ha, hp, hn, hcut, hm, hl, h6, h7⟩ := L
  by_contra bad
  interval_cases m <;> interval_cases z <;> norm_num [P, M, K, answer] at * <;>
    first | omega | (interval_cases h <;> first | omega | grind)

end Token47
