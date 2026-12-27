import Token47.Groups

/-! The three exceptional upper bounds, including the eight-set at order five. -/
open Finset
namespace Token47

def ends (m : ℕ) : Pick (Fin m) where
  right := triples univ
  A _ := ∅
  B _ := ∅
  top := true

theorem endsLegal (m : ℕ) : Legal (ends m) := by simp [Legal, ends]

theorem endsCover (m : ℕ) (hm : 3 ≤ m) : Covers (ends m) := by
  constructor
  · intro Q hQ
    exact Or.inl (mem_triples.mpr ⟨subset_univ _, hQ⟩)
  · intro e he i
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show e.card < (univ : Finset (Fin m)).card by simp [he]; omega)
    refine Or.inr (Or.inl ⟨insert v e,mem_triples.mpr ⟨subset_univ _,?_⟩,subset_insert _ _⟩)
    rw [card_insert_of_notMem hv,he]
  · exact fun _ _ ↦ Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem endsCard (m : ℕ) : cost (ends m) = m.choose 3 + 1 := by
  simp [cost, ends, triples, card_powersetCard]

def five : Pick (Fin 5) where
  right := {{0,1,2},{1,3,4},{2,3,4}}
  A e := if e = {1,2} then {2} else if e = {0,3} ∨ e = {0,4} then {0} else ∅
  B v := if v=0 then {0} else ∅
  top := true

lemma fiveLegal : Legal five := by
  unfold Legal
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma fiveCovers : Covers five := by
  constructor
  · decide +kernel
  · decide +kernel
  · exact fun _ _ ↦ Or.inr (Or.inl rfl)
  · exact Or.inl rfl

set_option maxHeartbeats 2000000 in
lemma fiveCard : cost five = 8 := by decide +kernel

theorem upper (m : ℕ) (hm : 3 ≤ m) :
    ∃ D : Finset (Cell (Fin m)), Dominates D ∧ D.card = answer m := by
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ 6 ≤ m by omega) with rfl|rfl|rfl|h
  · exact ⟨_,fromLayers (packed _ (endsLegal 3)) (endsCover 3 hm),
      by rw [pack_card, endsCard]; decide⟩
  · exact ⟨_,fromLayers (packed _ (endsLegal 4)) (endsCover 4 hm),
      by rw [pack_card, endsCard]; decide⟩
  · exact ⟨_,fromLayers (packed _ fiveLegal) fiveCovers, by rw [pack_card,fiveCard]; decide⟩
  · exact upperLarge m h

end Token47
