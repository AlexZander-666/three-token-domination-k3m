import Token47.Triangle

/-! At seven vertices and fourteen edges, the integral degree bound cannot have slack one. -/
open Finset
namespace Token47

lemma slack_subset {α : Type} [DecidableEq α] {s u : Finset α} {f g : α → ℕ}
    (hu : u ⊆ s) (hp : ∀ x ∈ s, f x ≤ g x) {k : ℕ}
    (h : ∑ x ∈ s, g x ≤ (∑ x ∈ s, f x) + k) :
    ∑ x ∈ u, g x ≤ (∑ x ∈ u, f x) + k := by
  have h' : ∑ x ∈ s \ u, f x ≤ ∑ x ∈ s \ u, g x :=
    sum_le_sum fun x hx ↦ hp x (mem_sdiff.mp hx).1
  have h1 := sum_sdiff hu (f:=f)
  have h2 := sum_sdiff hu (f:=g)
  omega

lemma slack_point {α : Type} [DecidableEq α] {s : Finset α} {f g : α → ℕ}
    (hp : ∀ x ∈ s, f x ≤ g x) {k : ℕ}
    (h : ∑ x ∈ s, g x ≤ (∑ x ∈ s, f x) + k) {x : α} (hx : x ∈ s) :
    g x ≤ f x + k := by
  simpa using slack_subset (singleton_subset_iff.mpr hx) hp h

variable {Y : Type} [DecidableEq Y] {V : Finset Y} {E : Finset (Finset Y)}

lemma sevenRegular (hE : E ⊆ pairs V) (hv : V.card = 7) (he : E.card = 14)
    (ht : (triangles V E).card ≤ 5) : ∀ v ∈ V, deg E v = 4 := by
  have h := squareUpper hE
  rw [hv,he] at h
  have hs := degreeTotal hE
  have heach (v : Y) (_ : v ∈ V) : 7*deg E v ≤ deg E v * deg E v + 12 :=
    pointSquare 3 _
  have hslack : ∑ v ∈ V, (deg E v * deg E v + 12) ≤ (∑ v ∈ V, 7*deg E v) + 1 := by
    rw [sum_add_distrib, ← mul_sum, hs]
    simp [hv]
    omega
  have hle (v : Y) (hx : v ∈ V) : deg E v ≤ 4 := by
    have hr := slack_point heach hslack hx
    by_contra bad
    nlinarith
  intro v hx
  have hslack' : ∑ _v ∈ V, 4 ≤ (∑ v ∈ V, deg E v) + 0 := by simp [hs,he,hv]
  exact le_antisymm (hle v hx) (by simpa using slack_point hle hslack' hx)

theorem strictSeven (hE : E ⊆ pairs V) (hv : V.card = 7) (he : E.card = 14) :
    6 ≤ (triangles V E).card := by
  by_contra bad
  have ht : (triangles V E).card = 5 := by
    have h := trianglesBound hE
    norm_num [hv, he, K, M] at h
    omega
  have reg := sevenRegular hE hv he ht.le
  have hpos (e : Finset Y) (hx : e ∈ E) : 1 ≤ codeg (triangles V E) e := by
    have h := edgeLower hE hx
    obtain ⟨hs,hc⟩ := mem_pairs.mp (hE hx)
    have hl : ∑ v ∈ e, deg E v = 8 := by
      rw [sum_congr rfl (show ∀ v ∈ e, deg E v = 4 from fun v hh ↦ reg v (hs hh))]
      simp [hc]
    omega
  have hs := triangleSum hE
  have hbudget : ∑ e ∈ E, codeg (triangles V E) e ≤ (∑ _e ∈ E, 1) + 1 := by
    simp [hs,ht,he]
  have hcap (v : Y) (h : v ∈ V) : ∑ e ∈ through E v, codeg (triangles V E) e ≤
      (∑ _e ∈ through E v, 1) + 0 := by
    have hb := slack_subset (through_sub E v) hpos hbudget
    have heven := triangleThrough hE v
    have hcard : (through E v).card = 4 := reg v h
    simp [hcard] at hb ⊢
    omega
  have upper (e : Finset Y) (hx : e ∈ E) : codeg (triangles V E) e ≤ 1 := by
    obtain ⟨hs',hc⟩ := mem_pairs.mp (hE hx)
    obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < e.card by omega)
    have hl (p) (hp : p ∈ through E v) := hpos p (through_sub E v hp)
    exact slack_point hl (hcap v (hs' hv')) (mem_through.mpr ⟨hx,hv'⟩)
  have hle := sum_le_sum upper
  rw [hs,ht] at hle
  simp [he] at hle

end Token47
