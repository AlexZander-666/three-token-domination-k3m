import Token47.Projection

/-! The two simultaneous restrictions on pairs of zero vertices. -/
open Finset
namespace Token47

lemma covering {A B : Type} [DecidableEq A] (s miss : Finset A) (T : Finset B)
    (block : B → Finset A)
    (h : ∀ e ∈ s, e ∈ miss ∨ ∃ Q ∈ T, e ∈ block Q) :
    s.card ≤ miss.card + ∑ Q ∈ T, (block Q).card := by
  have sub : s ⊆ miss ∪ T.biUnion block := by
    intro e he
    exact mem_union.mpr ((h e he).imp_right mem_biUnion.mpr)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

lemma countBy {A B : Type} [DecidableEq A] (s : Finset A) (T : Finset B)
    (block : B → Finset A)
    (h : ∀ e ∈ s, ∃ Q ∈ T, e ∈ block Q) :
    s.card ≤ ∑ Q ∈ T, (block Q).card := by
  simpa using covering s ∅ T block (fun e he ↦ Or.inr (h e he))

variable {Y : Type} [DecidableEq Y]

lemma pairIntersect (U Q : Finset Y) : within (pairs U) Q = pairs (Q ∩ U) := by
  ext e
  rw [mem_within, mem_pairs, mem_pairs, subset_inter_iff]
  tauto

lemma interSmall {Q U : Finset Y} (hc : Q.card=3) (hs : ¬ Q ⊆ U) :
    (Q ∩ U).card ≤ 2 := by
  by_contra hn
  have eq := eq_of_subset_of_card_le (show Q ∩ U ⊆ Q from inter_subset_left) (by omega)
  exact hs (inter_eq_left.mp eq)

lemma Psmall {n : ℕ} (h : n ≤ 2) : P n ≤ 1 := by
  interval_cases n <;> decide

lemma intCharge {Q : Finset Y} (hc : Q.card = 3) (U : Finset Y) :
    (within (pairs U) Q).card ≤ 1 + if Q ⊆ U then 2 else 0 := by
  rw [pairIntersect, sizePairs]
  split
  · next h => rw [inter_eq_left.mpr h, hc]; decide
  · next h => exact Psmall (interSmall hc h)

variable [Fintype Y] {S : Pick Y}

def missed (S : Pick Y) := (pairs (zeros S)).filter fun e ↦ ¬∃ Q ∈ S.right, e ⊆ Q

lemma missed_le (h : Covers S) : 2*(missed S).card ≤ extra S := by
  have hs : missed S ⊆ pairs (univ : Finset Y) := by
    intro e he
    have hc := (mem_pairs.mp (mem_filter.mp he).1).2
    exact mem_pairs.mpr ⟨subset_univ _,hc⟩
  have eq : (∑ e ∈ missed S, ((S.A e).card-1)) = 2*(missed S).card := by
    calc
      _ = ∑ _e ∈ missed S, 2 := by
        refine sum_congr rfl fun e he ↦ ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp he
        rw [saturated h hp hn]
        rfl
      _ = _ := by simp [Nat.mul_comm]
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.zero_le _)

lemma noMiss (h : Covers S) (hr : extra S = 0) {e : Finset Y}
    (he : e ∈ pairs (zeros S)) : ∃ Q ∈ S.right, e ⊆ Q := by
  by_contra hn
  have hm : e ∈ missed S := mem_filter.mpr ⟨he,hn⟩
  have hpos := card_pos.mpr (show (missed S).Nonempty from ⟨e,hm⟩)
  have := missed_le h
  omega

lemma innerCharge (l : Legal S) :
    (∑ Q ∈ S.right, (within (pairs (zeros S)) Q).card) ≤
      S.right.card + 2*(inner S).card := by
  have h := sum_le_sum (s:=S.right) (fun Q hQ ↦ intCharge (l Q hQ) (zeros S))
  rw [sum_add_distrib, ← sum_filter] at h
  simpa [inner,within,Nat.mul_comm] using h

theorem pairBound (l : Legal S) (h : Covers S) :
    2*P (zeros S).card ≤ 2*S.right.card + 4*(inner S).card + extra S := by
  have hl := covering (pairs (zeros S)) (missed S) S.right
    (fun Q ↦ within (pairs (zeros S)) Q) (by
      intro e he
      by_cases hq : ∃ Q ∈ S.right, e ⊆ Q
      · obtain ⟨Q,hQ,hs⟩ := hq
        exact Or.inr ⟨Q,hQ,mem_within.mpr ⟨he,hs⟩⟩
      · exact Or.inl (mem_filter.mpr ⟨he,hq⟩))
  rw [sizePairs] at hl
  have := innerCharge l
  have := missed_le h
  omega

theorem nonEdgeBound (l : Legal S) (h : Covers S) :
    2*P (zeros S).card + 6*(forced S).card ≤
      2*(deep S).card + 6*S.right.card + extra S := by
  have hl := covering (pairs (zeros S) \ deep S) (missed S) (S.right \ forced S)
    pairs (by
      intro e he
      obtain ⟨hp,hn⟩ := mem_sdiff.mp he
      by_cases hq : ∃ Q ∈ S.right, e ⊆ Q
      · obtain ⟨Q,hQ,hs⟩ := hq
        have heq := mem_pairs.mpr ⟨hs,(mem_pairs.mp hp).2⟩
        have hf : Q ∉ forced S := fun hf ↦
          hn (mem_within.mpr ⟨(mem_triangles.mp hf).2 heq,(mem_pairs.mp hp).1⟩)
        exact Or.inr ⟨Q,mem_sdiff.mpr ⟨hQ,hf⟩,heq⟩
      · exact Or.inl (mem_filter.mpr ⟨hp,hq⟩))
  have eq : (∑ Q ∈ S.right \ forced S, (pairs Q).card) =
      3*(S.right \ forced S).card := by
    calc
      _ = ∑ _Q ∈ S.right \ forced S, 3 := by
        refine sum_congr rfl fun Q hQ ↦ ?_
        rw [sizePairs, l Q (mem_sdiff.mp hQ).1]; rfl
      _ = _ := by simp [Nat.mul_comm]
  rw [eq] at hl
  have hp := card_sdiff_add_card_eq_card (deep_sub S)
  rw [sizePairs] at hp
  have := card_sdiff_add_card_eq_card (forced_sub h)
  have := missed_le h
  omega

end Token47
