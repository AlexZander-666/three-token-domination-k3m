import Token47.Mixed

/-! Exclusion of the exceptional ledger row with six vertices and four zero points. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y] {S : Pick Y}

def linkZ (S : Pick Y) (v : Y) := (zeros S).filter fun z ↦ ({z,v} : Finset Y) ∈ holes S
def fan (S : Pick Y) (v : Y) := (linkZ S v).image fun z ↦ ({z,v} : Finset Y)
lemma linkSub (S : Pick Y) (v : Y) : linkZ S v ⊆ zeros S := filter_subset _ _
lemma fanBound (S : Pick Y) (v : Y) : (fan S v).card ≤ (linkZ S v).card := card_image_le

lemma inFan {v z : Y} (hz : z ∈ zeros S) (he : ({z,v} : Finset Y) ∈ holes S) :
    ({z,v} : Finset Y) ∈ fan S v := mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,he⟩,rfl⟩

lemma tightSlots (l : Legal S) (h : Covers S) (hr : extra S = 0)
    (ht : P (zeros S).card = S.right.card + 2*(inner S).card)
    {Q : Finset Y} (hQ : Q ∈ S.right) :
    (within (pairs (zeros S)) Q).Nonempty := by
  have hc := countBy (pairs (zeros S)) S.right (fun R ↦ within (pairs (zeros S)) R) (by
    intro e he
    obtain ⟨R,hR,hs⟩ := noMiss h hr he
    exact ⟨R,hR,mem_within.mpr ⟨he,hs⟩⟩)
  have hp (R : Finset Y) (hR : R ∈ S.right) := intCharge (l R hR) (zeros S)
  have hsum : (∑ R ∈ S.right, (1 + if R ⊆ zeros S then 2 else 0)) ≤
      (∑ R ∈ S.right, (within (pairs (zeros S)) R).card)+0 := by
    rw [sum_add_distrib,← sum_filter]
    rw [sizePairs,ht] at hc
    simpa [inner,within,Nat.mul_comm] using hc
  have hpos := slack_point hp hsum hQ
  exact card_pos.mp (by omega)

lemma tightNoOuterPair (l : Legal S) (h : Covers S) (hr : extra S = 0)
    (ht : P (zeros S).card = S.right.card + 2*(inner S).card)
    {e Q : Finset Y} (he : e ∈ far S) (hQ : Q ∈ S.right) (hs : e ⊆ Q) : False := by
  obtain ⟨p,hp⟩ := tightSlots l h hr ht hQ
  obtain ⟨hpair,hep⟩ := mem_within.mp hp
  obtain ⟨hpz,hpc⟩ := mem_pairs.mp hpair
  obtain ⟨heh,hec⟩ := mem_within.mp he
  have hd : Disjoint p e := disjoint_left.mpr fun _ hx hy ↦
    mem_compl.mp (hec hy) (hpz hx)
  have hle := card_le_card (union_subset hep hs)
  rw [card_union_of_disjoint hd,hpc,(hole_iff.mp heh).1,l Q hQ] at hle
  omega

lemma tightCut (l : Legal S) (h : Covers S) (hr : extra S = 0)
    (ht : P (zeros S).card = S.right.card + 2*(inner S).card)
    (hc : (zeros S)ᶜ.card = 2) (he : 0 < (far S).card) :
    (across S).card ≤ (zeros S).card := by
  obtain ⟨e,he'⟩ := card_pos.mp he
  obtain ⟨hp,hs⟩ := mem_within.mp he'
  have h2 := (hole_iff.mp hp).1
  have heq := eq_of_subset_of_card_le hs (by omega)
  obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp h2
  have hdis : Disjoint (linkZ S v) (linkZ S w) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have htr := triFrom (holes_sub S) (mem_filter.mp hz).2 (mem_filter.mp hz').2 hp
    exact tightNoOuterPair l h hr ht he' (forced_sub h htr) (subset_insert z _)
  have hin : across S ⊆ fan S v ∪ fan S w := by
    intro e he
    obtain ⟨z,hz,y,hy,rfl⟩ := acrossRep he
    rw [← heq,mem_insert,mem_singleton] at hy
    have hall := inFan hz (mem_boundary.mp he).1
    rcases hy with rfl|rfl
    · exact mem_union_left _ hall
    · exact mem_union_right _ hall
  have hcard := card_le_card (union_subset (linkSub S v) (linkSub S w))
  rw [card_union_of_disjoint hdis] at hcard
  exact (card_le_card hin).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (fanBound S v) (fanBound S w)).trans hcard))

theorem excludeSix (l : Legal S) (h : Covers S) (hm : Fintype.card Y = 6)
    (hz : (zeros S).card = 4) (hb : doubleExtra S = 0) (hh : (holes S).card = 10)
    (hd : S.right.card = 4) (hu : (inner S).card = 1) (hr : extra S = 0)
    (ha : (deep S).card = 3) : False := by
  have hcap := acrossBound l h
  rw [hb,Nat.mul_zero] at hcap
  have hfc := farCap S
  norm_num [hm,hz,P] at hfc
  have := holesSplit S
  have := rightSplit l
  have ht : P (zeros S).card = S.right.card + 2*(inner S).card := by rw [hz,hd,hu]; rfl
  have he : 0 < (far S).card := by omega
  have hc : (zeros S)ᶜ.card = 2 := by rw [card_compl,hm,hz]
  have := tightCut l h hr ht hc he
  omega

end Token47
