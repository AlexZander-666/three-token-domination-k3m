import Token47.Packing
import Token47.Large

/-! Two classes of vertices giving a sharp upper bound in every order from six on. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y]

def groups (G : Finset Y) : Pick Y where
  right := ∅
  A e := (if e ⊆ G then {0} else ∅) ∪ (if e ⊆ Gᶜ then {1} else ∅)
  B v := {if v ∈ G then 0 else 1}
  top := false

lemma inGroup {G e : Finset Y} (h : e ⊆ G) : 0 ∈ (groups G).A e := by
  simp [groups, h]
lemma offGroup {G e : Finset Y} (h : e ⊆ Gᶜ) : 1 ∈ (groups G).A e := by
  simp [groups, h]

theorem groupsCover {G : Finset Y} (hg : 2 ≤ G.card) (hk : 2 ≤ Gᶜ.card) :
    Covers (groups G) := by
  constructor
  · intro Q hQ
    right
    have h := card_inter_add_card_sdiff Q G
    rw [sdiff_eq_inter_compl] at h
    by_cases h' : 2 ≤ (Q ∩ G).card
    · obtain ⟨e,he,h2⟩ := exists_subset_card_eq h'
      exact ⟨e,mem_pairs.mpr ⟨he.trans inter_subset_left,h2⟩,
        0,inGroup (he.trans inter_subset_right)⟩
    · obtain ⟨e,he,h2⟩ := exists_subset_card_eq (show 2 ≤ (Q ∩ Gᶜ).card by omega)
      exact ⟨e,mem_pairs.mpr ⟨he.trans inter_subset_left,h2⟩,
        1,offGroup (he.trans inter_subset_right)⟩
  · intro e he i
    by_cases hx : ∃ v ∈ e, i ≠ (if v ∈ G then (0 : Left) else 1)
    · obtain ⟨v,hv,hn⟩ := hx
      exact Or.inr (Or.inr ⟨v,hv,_,mem_singleton_self _,hn⟩)
    · left
      push Not at hx
      by_cases hi : i = 0
      · subst i
        apply inGroup
        intro v hv
        by_contra h
        simpa [h] using hx v hv
      · have hk' : e ⊆ Gᶜ := by
          intro v hv
          apply mem_compl.mpr
          intro h
          exact hi (by simpa [h] using hx v hv)
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
        have hv' := mem_compl.mp (hk' hv)
        rw [show i=1 by simpa [hv'] using hx v hv]
        exact offGroup hk'
  · intro v j
    by_cases hj : j ∈ (groups G).B v
    · exact Or.inl hj
    right; right
    by_cases hv : v ∈ G
    · obtain ⟨w,hw,hn⟩ := exists_mem_ne hg v
      have he : ({w,v} : Finset Y) ⊆ G := by
        exact insert_subset_iff.mpr ⟨hw,singleton_subset_iff.mpr hv⟩
      exact ⟨{w,v},card_pair hn,by simp,0,inGroup he,
        Ne.symm (by simpa [groups,hv] using hj)⟩
    · obtain ⟨w,hw,hn⟩ := exists_mem_ne hk v
      have he : ({w,v} : Finset Y) ⊆ Gᶜ := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hw,mem_compl.mpr hv⟩
      exact ⟨{w,v},card_pair hn,by simp,1,offGroup he,
        Ne.symm (by simpa [groups,hv] using hj)⟩
  · obtain ⟨v,_⟩ := card_pos.mp (show 0 < G.card by omega)
    exact Or.inr ⟨v,singleton_nonempty _⟩

lemma sumSubsets (G : Finset Y) :
    (∑ e ∈ pairs (univ : Finset Y), if e ⊆ G then 1 else 0) = P G.card := by
  have eq : (pairs (univ : Finset Y)).filter (· ⊆ G) = pairs G := by
    ext e
    simp [and_comm]
  rw [← sum_filter,eq]
  simp

theorem groupCost (G : Finset Y) :
    cost (groups G) = P G.card + P Gᶜ.card + Fintype.card Y := by
  have ea (e : Finset Y) : ((groups G).A e).card =
      (if e ⊆ G then 1 else 0) + (if e ⊆ Gᶜ then 1 else 0) := by
    by_cases h : e ⊆ G <;> by_cases k : e ⊆ Gᶜ <;> simp [groups,h,k]
  unfold cost
  simp_rw [ea]
  rw [sum_add_distrib, sumSubsets, sumSubsets]
  simp [groups]


theorem balancedCost {m : ℕ} (hm : 6 ≤ m) :
    P (m/2) + P (m-m/2) + m = answer m := by
  have h := answer_add_M hm
  have a := twoP m
  have b := twoP (m/2)
  have c := twoP (m-m/2)
  have e : (m/2)*(m/2) + (m-m/2)*(m-m/2) + 2*M m = m*m := by
    have hhalf := sqMod m
    unfold M
    rcases (show m-m/2 = m/2 ∨ m-m/2 = m/2+1 by omega) with he|he
    · have hg : m*m = 4*((m/2)*(m/2)) := by
        calc
          _ = (2*(m/2))*(2*(m/2)) := by conv_lhs => rw [show m=2*(m/2) by omega]
          _ = _ := by ring
      rw [he]
      omega
    · have hg : m*m = 4*((m/2)*(m/2))+4*(m/2)+1 := by
        calc
          _ = (2*(m/2)+1)*(2*(m/2)+1) := by conv_lhs => rw [show m=2*(m/2)+1 by omega]
          _ = _ := by ring
      rw [he, show (m/2+1)*(m/2+1) = (m/2)*(m/2) + 2*(m/2) + 1 by ring]
      omega
  omega

theorem upperLarge (m : ℕ) (hm : 6 ≤ m) :
    ∃ D : Finset (Cell (Fin m)), Dominates D ∧ D.card = answer m := by
  obtain ⟨G,_,hg⟩ := exists_subset_card_eq
    (show m/2 ≤ (univ : Finset (Fin m)).card by simp; omega)
  have hk : Gᶜ.card = m-m/2 := by rw [card_compl,Fintype.card_fin,hg]
  have hl : Legal (groups G) := by simp [Legal,groups]
  refine ⟨Pack (groups G),fromLayers (packed _ hl)
    (groupsCover (by omega) (by omega)),?_⟩
  rw [pack_card, groupCost,hg,hk,Fintype.card_fin,balancedCost hm]

end Token47
