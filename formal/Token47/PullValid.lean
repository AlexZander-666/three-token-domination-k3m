import Token47.Packing

/-! Canonical layer data for every family of three-token configurations. -/
namespace Token47

variable {Y : Type} [DecidableEq Y] [Fintype Y] {D : Finset (Cell Y)}

/-- Decoding requires only that each selected configuration have three tokens. -/
theorem pulledValid (h : ∀ p ∈ D, p.card = 3) : Represents (Pull D) D where
  legal := fun _ hQ ↦ (mem_triples.mp (Finset.mem_filter.mp hQ).1).2
  valid := h
  right := by intro Q hQ; simp [Pull, hQ]
  first := by intro e _ i; simp [Pull]
  second := by intro v j; simp [Pull]
  last := by simp [Pull]

/-- The four cover conditions test closed domination of the same selected family. -/
theorem canonicalLayers (h : ∀ p ∈ D, p.card = 3) : Dominates D ↔ Covers (Pull D) :=
  layers_iff (pulledValid h)

/-- Packing the decoded data recovers the original family. -/
theorem canonicalPack (h : ∀ p ∈ D, p.card = 3) : Pack (Pull D) = D :=
  pack_eq _ (pulledValid h)

/-- The layer cost counts each selected configuration exactly once. -/
theorem canonicalCost (h : ∀ p ∈ D, p.card = 3) : cost (Pull D) = D.card := by
  rw [← pack_card, canonicalPack h]

end Token47
