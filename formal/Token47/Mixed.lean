import Token47.Cut

/-! Every zero point needs two distinct incident labels if the all-left triple is absent. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y] {S : Pick Y}

def stars (v : Y) := through (pairs (univ : Finset Y)) v
def incidentExtra (S : Pick Y) (v : Y) := ∑ e ∈ stars v, ((S.A e).card - 1)

theorem needTwo (h : Covers S) (hc : S.top.toNat = 0) {v : Y} (hv : v ∈ zeros S) :
    2 ≤ ∑ e ∈ stars v, (S.A e).card := by
  let L := (stars v).biUnion S.A
  have hle : L.card ≤ ∑ e ∈ stars v, (S.A e).card := card_biUnion_le
  by_contra bad
  obtain ⟨j,hj⟩ := smallLabel L (by omega)
  rcases h.second v j with hb|hx|⟨e,he,he',i,hi,hne⟩
  · rw [zero_iff.mp hv] at hb; simp at hb
  · rw [hx] at hc; contradiction
  · have hs : e ∈ stars v := mem_through.mpr ⟨mem_pairs.mpr ⟨subset_univ _,he⟩,he'⟩
    exact hne (hj i (mem_biUnion.mpr ⟨e,hs,hi⟩)).symm

lemma degreeCharge (h : Covers S) (hc : S.top.toNat = 0) {v : Y} (hv : v ∈ zeros S) :
    2 + deg (holes S) v ≤ (Fintype.card Y - 1) + incidentExtra S v := by
  have e : (stars v).filter (fun e ↦ (S.A e).card = 0) = through (holes S) v := by
    ext e
    simp [stars, and_comm,and_assoc]
  have s : (stars v).card = Fintype.card Y - 1 := by
    change deg (pairs univ) v = _
    rw [pairDegree (mem_univ v),card_univ]
  have hs := extraCount (stars v) (fun e ↦ (S.A e).card)
  rw [e,s] at hs
  have := needTwo h hc hv
  unfold deg incidentExtra
  omega

theorem extraTwice (S : Pick Y) :
    (∑ v : Y, incidentExtra S v) = 2 * extra S := by
  unfold incidentExtra stars through extra
  rw [transpose univ (pairs univ) (fun v e ↦ v ∈ e) (fun _ e ↦ (S.A e).card-1), mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  have eq : (univ : Finset Y).filter (· ∈ e) = e := by ext; simp
  rw [eq]
  simp [(mem_pairs.mp he).2]

lemma degZerosLower (S : Pick Y) :
    (holes S).card + (deep S).card ≤
      (∑ v ∈ zeros S, deg (holes S) v) + (far S).card := by
  have hq (e) (he : e ∈ holes S) :
      1 + (if e ⊆ zeros S then 1 else 0) ≤
        ((zeros S).filter (· ∈ e)).card + (if e ⊆ (zeros S)ᶜ then 1 else 0) := by
    rw [filter_mem_eq_inter]
    by_cases h1 : e ⊆ zeros S
    · rw [inter_eq_right.mpr h1, (hole_iff.mp he).1, if_pos h1]
      omega
    rw [if_neg h1]
    by_cases h2 : e ⊆ (zeros S)ᶜ
    · rw [if_pos h2]; omega
    rw [if_neg h2]
    have hn : (zeros S ∩ e).Nonempty := by
      by_contra hbad
      apply h2
      intro v hv
      exact mem_compl.mpr (fun h ↦ hbad ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
    exact card_pos.mpr hn
  have eq : (∑ v ∈ zeros S, deg (holes S) v) =
      ∑ e ∈ holes S, ((zeros S).filter (· ∈ e)).card :=
    transposeCard _ _ (fun v e ↦ v ∈ e)
  rw [eq]
  have ht := sum_le_sum hq
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at ht
  simpa [deep, far, within] using ht

theorem mixedBound (h : Covers S) (hc : S.top.toNat = 0) (hm : 3 ≤ Fintype.card Y) :
    (deep S).card + (holes S).card ≤
      (zeros S).card*(Fintype.card Y-3) + 2*extra S + P (Fintype.card Y-(zeros S).card) := by
  have he := sum_le_sum (s:=zeros S) (fun _ hv ↦ degreeCharge h hc hv)
  rw [sum_add_distrib,sum_add_distrib] at he
  simp at he
  have het : (∑ v ∈ zeros S, incidentExtra S v) ≤ 2*extra S := by
    rw [← extraTwice]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  have heq : (zeros S).card*(Fintype.card Y-1) =
      (zeros S).card*(Fintype.card Y-3)+(zeros S).card*2 := by
    rw [← Nat.mul_add,show Fintype.card Y-3+2=Fintype.card Y-1 by omega]
  have := degZerosLower S
  have := farCap S
  omega

end Token47
