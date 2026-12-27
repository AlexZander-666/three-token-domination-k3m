import Token47.Local

/-! Counting a cut and the forced right triples on both sides. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y]

def boundary (F : Finset (Finset Y)) (Z : Finset Y) :=
  F.filter fun e ↦ ¬e ⊆ Z ∧ ¬e ⊆ Zᶜ

@[simp] theorem mem_boundary {F : Finset (Finset Y)} {e Z : Finset Y} :
    e ∈ boundary F Z ↔ e ∈ F ∧ ¬e ⊆ Z ∧ ¬e ⊆ Zᶜ := mem_filter

lemma splitCard {F : Finset (Finset Y)} (Z : Finset Y)
    (hf : ∀ e ∈ F, e.Nonempty) :
    (within F Z).card + (within F Zᶜ).card + (boundary F Z).card = F.card := by
  have h0 : Disjoint (within F Z) (within F Zᶜ) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨x,hx⟩ := hf e (mem_within.mp he).1
    exact mem_compl.mp ((mem_within.mp he').2 hx) ((mem_within.mp he).2 hx)
  have h1 : Disjoint (within F Z ∪ within F Zᶜ) (boundary F Z) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨_,hx,hy⟩ := mem_boundary.mp he'
    exact (mem_union.mp he).elim (fun g ↦ hx (mem_within.mp g).2)
      (fun g ↦ hy (mem_within.mp g).2)
  have he : within F Z ∪ within F Zᶜ ∪ boundary F Z = F := by
    ext e
    simp only [mem_union,mem_within,mem_boundary]
    tauto
  rw [← card_union_of_disjoint h0, ← card_union_of_disjoint h1,he]

lemma cutRep {e Z : Finset Y} (hc : e.card=2) (h : ¬e ⊆ Z) (h' : ¬e ⊆ Zᶜ) :
    ∃ v ∈ Z, ∃ w ∈ Zᶜ, e = {v,w} := by
  obtain ⟨v,w,hn,rfl⟩ := card_eq_two.mp hc
  simp only [insert_subset_iff,singleton_subset_iff,mem_compl] at h h'
  by_cases hv : v ∈ Z
  · exact ⟨v,hv,w,mem_compl.mpr (fun hw ↦ h ⟨hv,hw⟩),rfl⟩
  · exact ⟨w,by by_contra hw; exact h' ⟨hv,hw⟩,v,mem_compl.mpr hv,pair_comm _ _⟩

lemma mixedPairs {Q : Finset Y} (Z : Finset Y) (hq : Q.card=3) :
    (boundary (pairs Q) Z).card ≤ 2 := by
  have eq := splitCard (F:=pairs Q) Z
    (fun _ he ↦ card_pos.mp (by rw [(mem_pairs.mp he).2]; decide))
  rw [pairIntersect,pairIntersect,sizePairs,sizePairs,sizePairs,hq,inter_comm Z Q,inter_comm Zᶜ Q] at eq
  have ha := card_inter_add_card_sdiff Q Z
  rw [sdiff_eq_inter_compl,hq] at ha
  generalize (Q ∩ Z).card = j at eq ha
  generalize (Q ∩ Zᶜ).card = k at eq ha
  have hj : j ≤ 3 := by omega
  have hk : k ≤ 3 := by omega
  interval_cases j <;> interval_cases k <;> norm_num [P] at eq <;> try omega
  all_goals simp [eq]

variable {S : Pick Y}
def across (S : Pick Y) := boundary (holes S) (zeros S)
def outer (S : Pick Y) := within S.right (zeros S)ᶜ
def far (S : Pick Y) := within (holes S) (zeros S)ᶜ
def bridge (S : Pick Y) := boundary S.right (zeros S)

lemma holesSplit (S : Pick Y) : (deep S).card + (far S).card + (across S).card =
    (holes S).card :=
  splitCard _ (fun _ h ↦ card_pos.mp (by rw [(hole_iff.mp h).1]; decide))

lemma rightSplit (l : Legal S) :
    (inner S).card + (outer S).card + (bridge S).card = S.right.card :=
  splitCard _ (fun Q h ↦ card_pos.mp (by rw [l Q h]; decide))

lemma acrossRep {e : Finset Y} (he : e ∈ across S) :
    ∃ v ∈ zeros S, ∃ w ∈ (zeros S)ᶜ, e = {v,w} := by
  obtain ⟨hp,h,h'⟩ := mem_boundary.mp he
  exact cutRep (hole_iff.mp hp).1 h h'

omit [DecidableEq Y] in
lemma heavyDisjoint {v : Y} (hv : v ∈ zeros S) : v ∉ heavy S := by
  simp [zero_iff.mp hv]

lemma acrossWithin {Q e : Finset Y} (he : e ∈ across S) (hq : Q ∈ S.right)
    (hs : e ⊆ Q) : Q ∈ bridge S ∧ e ∈ boundary (pairs Q) (zeros S) := by
  obtain ⟨hp,h,h'⟩ := mem_boundary.mp he
  exact ⟨mem_boundary.mpr ⟨hq,fun hu ↦ h (hs.trans hu),fun hu ↦ h' (hs.trans hu)⟩,
    mem_boundary.mpr ⟨mem_pairs.mpr ⟨hs,(hole_iff.mp hp).1⟩,h,h'⟩⟩


def heavyPairs (S : Pick Y) : Finset (Finset Y) :=
  ((zeros S) ×ˢ (heavy S)).image fun p ↦ {p.1,p.2}

lemma heavyPairsBound (S : Pick Y) :
    (heavyPairs S).card ≤ (zeros S).card * doubleExtra S := by
  unfold heavyPairs
  exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_left _ (heavy_le S))

lemma acrossBound (l : Legal S) (h : Covers S) :
    (across S).card ≤ (zeros S).card * doubleExtra S + 2*(bridge S).card := by
  have hs := covering (across S) (heavyPairs S) (bridge S)
    (fun Q ↦ boundary (pairs Q) (zeros S)) (by
      intro e he
      obtain ⟨v,hv,w,_,rfl⟩ := acrossRep he
      by_cases hw : w ∈ heavy S
      · exact Or.inl (mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hv,hw⟩,rfl⟩)
      · obtain ⟨Q,hQ,hsub⟩ := crossWitness h hv hw (mem_boundary.mp he).1
        exact Or.inr ⟨Q,acrossWithin he hQ hsub⟩)
  have ht := sum_le_sum (s:=bridge S) (fun Q hQ ↦
    mixedPairs (zeros S) (l Q (mem_boundary.mp hQ).1))
  have ht' : (∑ _Q ∈ bridge S, 2) = 2*(bridge S).card := by simp [Nat.mul_comm]
  rw [ht'] at ht
  exact hs.trans (Nat.add_le_add (heavyPairsBound S) ht)

lemma farBound (h : Covers S) :
    (far S).card ≤ M (Fintype.card Y - (zeros S).card) + (outer S).card := by
  have hb := weakBound (restrictPairs (U:=(zeros S)ᶜ) (holes_sub S))
  rw [card_compl] at hb
  exact hb.trans (Nat.add_le_add_left (card_le_card (induced_forced h _)) _)

lemma farCap (S : Pick Y) : (far S).card ≤ P (Fintype.card Y - (zeros S).card) := by
  have h := card_le_card (restrictPairs (U:=(zeros S)ᶜ) (holes_sub S))
  rw [sizePairs,card_compl] at h
  exact h

theorem cutBound (l : Legal S) (h : Covers S) :
    (holes S).card + 2*(inner S).card ≤
      (deep S).card + M (Fintype.card Y-(zeros S).card) +
        (zeros S).card*doubleExtra S + 2*S.right.card := by
  have := holesSplit S
  have := rightSplit l
  have := acrossBound l h
  have := farBound h
  omega

end Token47
