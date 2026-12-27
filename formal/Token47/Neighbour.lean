import Token47.Families

/-! Degree as a neighbor count. Every common neighbor completes a triangle. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y]

lemma noLoop {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V)
    {x y : Y} (h : ({x,y} : Finset Y) ∈ E) : x ≠ y := by
  rintro rfl
  have := (mem_pairs.mp (hE h)).2
  simp at this

lemma incidentRep {e : Finset Y} {x : Y} (he : e.card = 2) (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨u,v,h,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_,h,rfl⟩
  · exact ⟨_,h.symm,pair_comm _ _⟩

def nbr (V : Finset Y) (E : Finset (Finset Y)) (x : Y) :=
  V.filter fun y ↦ ({x,y} : Finset Y) ∈ E

@[simp] lemma mem_nbr {V : Finset Y} {E : Finset (Finset Y)} {x y : Y} :
    y ∈ nbr V E x ↔ y ∈ V ∧ ({x,y} : Finset Y) ∈ E := mem_filter

lemma nbrCard {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V) (x : Y) :
    (nbr V E x).card = deg E x := by
  apply card_bij (fun y _ ↦ ({x,y} : Finset Y))
  · intro y hy
    exact mem_through.mpr ⟨(mem_nbr.mp hy).2,by simp⟩
  · intro y hy z _ he
    have hs : y ∈ ({x,z} : Finset Y) := he ▸ (by simp : y ∈ ({x,y} : Finset Y))
    simpa [Ne.symm (noLoop hE (mem_nbr.mp hy).2)] using hs
  · intro e he
    obtain ⟨hp,hx⟩ := mem_through.mp he
    obtain ⟨hsub,hcard⟩ := mem_pairs.mp (hE hp)
    obtain ⟨y,_,rfl⟩ := incidentRep hcard hx
    exact ⟨y,mem_nbr.mpr ⟨hsub (by simp),hp⟩,rfl⟩

lemma pairDegree {Q : Finset Y} {v : Y} (hv : v ∈ Q) :
    deg (pairs Q) v = Q.card - 1 := by
  have eq : nbr Q (pairs Q) v = Q.erase v := by
    ext x
    rw [mem_nbr,mem_erase]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨(noLoop (V:=Q) (Subset.refl _) he).symm,hx⟩
    · rintro ⟨hne,hx⟩
      exact ⟨hx,mem_pairs.mpr ⟨insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hx⟩,
        card_pair hne.symm⟩⟩
  rw [← nbrCard (V:=Q) (Subset.refl _), eq, card_erase_of_mem hv]

lemma triangleThrough {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V) (v : Y) :
    (∑ e ∈ through E v, codeg (triangles V E) e) = 2*deg (triangles V E) v := by
  rw [codegSum]
  calc
    _ = ∑ Q ∈ triangles V E, if v ∈ Q then 2 else 0 := by
      refine sum_congr rfl fun Q hQ ↦ ?_
      rw [← through_eq, triangleWithin hE hQ]
      split
      · next hv =>
        change deg _ _ = _
        rw [pairDegree hv,(mem_triangles.mp hQ).1.2]
      · next hv =>
        have eq : through (pairs Q) v = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he,h⟩ := mem_through.mp he
          exact hv ((mem_pairs.mp he).1 h)
        rw [eq,card_empty]
    _ = _ := by rw [← sum_filter]; simp [deg,through,Nat.mul_comm]

lemma triFrom {V : Finset Y} {E : Finset (Finset Y)}
    (hE : E ⊆ pairs V) {x y z : Y} (hx : ({x,y} : Finset Y) ∈ E)
    (hy : ({x,z} : Finset Y) ∈ E) (hz : ({y,z} : Finset Y) ∈ E) :
    ({x,y,z} : Finset Y) ∈ triangles V E := by
  have h1 := noLoop hE hx
  have h2 := noLoop hE hy
  have h3 := noLoop hE hz
  have hu := (mem_pairs.mp (hE hx)).1
  have hv := (mem_pairs.mp (hE hy)).1
  simp only [insert_subset_iff,singleton_subset_iff] at hu hv
  rw [mem_triangles]
  refine ⟨⟨?_,card_eq_three.mpr ⟨x,y,z,h1,h2,h3,rfl⟩⟩,?_⟩
  · simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hu.1,hu.2,hv.2⟩
  · intro e he
    obtain ⟨hs,hcard⟩ := mem_pairs.mp he
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at hs
    have hxy : ({y,x} : Finset Y) ∈ E := by rw [pair_comm]; exact hx
    have hxz : ({z,x} : Finset Y) ∈ E := by rw [pair_comm]; exact hy
    have hyz : ({z,y} : Finset Y) ∈ E := by rw [pair_comm]; exact hz
    grind


lemma commonBound {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V)
    {x y : Y} (h : ({x,y} : Finset Y) ∈ E) :
    (nbr V E x ∩ nbr V E y).card ≤ codeg (triangles V E) {x,y} := by
  apply card_le_card_of_injOn (fun z ↦ ({x,y,z} : Finset Y))
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    exact mem_above.mpr ⟨triFrom hE h (mem_nbr.mp hx).2 (mem_nbr.mp hy).2,
      by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  · intro z hz w _ he
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    change ({x,y,z} : Finset Y) = {x,y,w} at he
    have hm : z ∈ ({x,y,w} : Finset Y) := he ▸ (by simp : z ∈ ({x,y,z} : Finset Y))
    simpa [(noLoop hE (mem_nbr.mp hx).2).symm, (noLoop hE (mem_nbr.mp hy).2).symm]
      using hm

lemma edgeLower {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V)
    {e : Finset Y} (he : e ∈ E) :
    (∑ v ∈ e, deg E v) ≤ codeg (triangles V E) e + V.card := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_pairs.mp (hE he)).2
  have hl := commonBound hE he
  have hj : (nbr V E x ∪ nbr V E y).card ≤ V.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h := card_union_add_card_inter (nbr V E x) (nbr V E y)
  rw [nbrCard hE,nbrCard hE] at h
  rw [sum_pair hxy]
  omega

end Token47
