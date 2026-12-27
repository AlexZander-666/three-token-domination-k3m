import Token47.Packing

/-! Decoding a legal choice recovers all four layers, even before checking domination. -/

open Finset
namespace Token47

variable {Y : Type} [DecidableEq Y] [Fintype Y] (S : Pick Y)

/-- The one-left layer is indexed only by right pairs. No other values of `A` are stored. -/
theorem pull_pack (hl : Legal S) :
    (Pull (Pack S)).right = S.right ∧
    (∀ e : Finset Y, e.card = 2 → (Pull (Pack S)).A e = S.A e) ∧
    (Pull (Pack S)).B = S.B ∧
    (Pull (Pack S)).top = S.top := by
  have r := packed S hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext Q
    constructor
    · intro h
      obtain ⟨hq, hz⟩ := mem_filter.mp h
      exact (r.right Q (mem_triples.mp hq).2).mp hz
    · intro h
      have hq := hl Q h
      exact mem_filter.mpr ⟨mem_triples.mpr ⟨subset_univ _, hq⟩, (r.right Q hq).mpr h⟩
  · intro e he
    ext i
    simp [Pull, r.first e he i]
  · funext v
    ext j
    simp [Pull, r.second v j]
  · simp [Pull, r.last]

/-- Closed domination of the packed set is equivalent to the four coverage conditions. -/
theorem dominates_pack_iff (hl : Legal S) : Dominates (Pack S) ↔ Covers S :=
  layers_iff (packed S hl)

end Token47
