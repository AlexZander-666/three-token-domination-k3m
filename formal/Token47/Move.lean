import Token47.Token

/-! Checking the symmetric difference predicate before splitting the four layers. -/
open Finset
namespace Token47

variable {Y : Type} [DecidableEq Y]

def Up (s t : Finset Y) : Prop := s ⊆ t ∧ s.card + 1 = t.card

theorem singleDiff (s t : Finset Y) :
    (∃ y, symmDiff s t = {y}) ↔ Up s t ∨ Up t s := by
  have aux : ∀ a b : Finset Y, Up a b → ∃ y, symmDiff a b = {y} := by
    rintro a b ⟨hle, hcard⟩
    have hs : (b \ a).card = 1 := by rw [card_sdiff_of_subset hle]; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp hs
    refine ⟨y, ?_⟩
    rw [← hy]
    ext x
    simp only [mem_symmDiff, mem_sdiff]
    exact ⟨fun h ↦ h.resolve_left (fun g ↦ g.2 (hle g.1)), Or.inr⟩
  constructor
  · rintro ⟨y, hy⟩
    have hd (x : Y) : (x ∈ s ∧ x ∉ t ∨ x ∈ t ∧ x ∉ s) ↔ x = y := by
      rw [← mem_symmDiff, hy, mem_singleton]
    rcases (hd y).mpr rfl with ⟨hys,hyt⟩|⟨hyt,hys⟩
    · right
      have he : s = insert y t := by
        ext x
        have := hd x
        rw [mem_insert]
        grind
      rw [he]
      exact ⟨subset_insert _ _, (card_insert_of_notMem hyt).symm⟩
    · left
      have he : t = insert y s := by
        ext x
        have := hd x
        rw [mem_insert]
        grind
      rw [he]
      exact ⟨subset_insert _ _, (card_insert_of_notMem hys).symm⟩
  · rintro (h|h)
    · exact aux s t h
    · rw [symmDiff_comm]
      exact aux t s h

theorem adjSides {p q : Cell Y} : Adj p q ↔
    (Up p.toLeft q.toLeft ∨ Up q.toLeft p.toLeft) ∧
    (Up p.toRight q.toRight ∨ Up q.toRight p.toRight) := by
  rw [← singleDiff, ← singleDiff]
  constructor
  · rintro ⟨i,y,h⟩
    refine ⟨⟨i, ?_⟩, ⟨y, ?_⟩⟩
    · ext j
      have he := congrArg (fun s ↦ Sum.inl j ∈ s) h
      simpa only [mem_symmDiff, mem_insert, mem_singleton, mem_toLeft,
        Sum.inl.injEq, reduceCtorEq, or_false, eq_iff_iff] using he
    · ext v
      have he := congrArg (fun s ↦ Sum.inr v ∈ s) h
      simpa only [mem_symmDiff, mem_insert, mem_singleton, mem_toRight,
        Sum.inr.injEq, reduceCtorEq, false_or, eq_iff_iff] using he
  · rintro ⟨⟨i,hl⟩,⟨y,hr⟩⟩
    refine ⟨i, y, ?_⟩
    ext x
    cases x with
    | inl j =>
      have he := congrArg (fun s ↦ j ∈ s) hl
      simpa only [mem_symmDiff, mem_insert, mem_singleton, mem_toLeft,
        Sum.inl.injEq, reduceCtorEq, or_false, eq_iff_iff] using he
    | inr v =>
      have he := congrArg (fun s ↦ v ∈ s) hr
      simpa only [mem_symmDiff, mem_insert, mem_singleton, mem_toRight,
        Sum.inr.injEq, reduceCtorEq, false_or, eq_iff_iff] using he

theorem adjComm (p q : Cell Y) : Adj p q ↔ Adj q p := by
  simp only [Adj, symmDiff_comm p q]

end Token47
