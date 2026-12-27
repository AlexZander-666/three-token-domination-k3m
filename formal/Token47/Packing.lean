import Token47.Layers

/-! Encoding, decoding and exact cost. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y]

def Pull (D : Finset (Cell Y)) : Pick Y where
  right := (triples univ).filter fun Q ↦ zero Q ∈ D
  A e := univ.filter fun i ↦ one i e ∈ D
  B v := univ.filter fun j ↦ two j v ∈ D
  top := decide (three Y ∈ D)

theorem pulled {D : Finset (Cell Y)} (h : Dominates D) : Represents (Pull D) D where
  legal := by intro Q hq; simp [Pull] at hq; exact hq.1
  valid := h.1
  right := by intro Q hQ; simp [Pull, hQ]
  first := by intro e _ i; simp [Pull]
  second := by intro v j; simp [Pull]
  last := by simp [Pull]

variable (S : Pick Y)
def pack0 := S.right.image zero
def pack1 := (pairs (univ : Finset Y)).biUnion fun e ↦
  (S.A e).image fun i ↦ one i e
def pack2 := (univ : Finset Y).biUnion fun v ↦ (S.B v).image fun j ↦ two j v
def pack3 := if S.top then ({three Y} : Finset (Cell Y)) else ∅
def Pack := pack0 S ∪ pack1 S ∪ pack2 S ∪ pack3 S

def cost := S.right.card + (∑ e ∈ pairs univ, (S.A e).card) +
  (∑ v, (S.B v).card) + S.top.toNat

lemma memPack (p : Cell Y) : p ∈ Pack S ↔
    ((∃ Q ∈ S.right, zero Q = p) ∨
      (∃ e : Finset Y, e.card = 2 ∧ ∃ i ∈ S.A e, one i e = p) ∨
      (∃ v, ∃ j ∈ S.B v, two j v = p) ∨ S.top = true ∧ p = three Y) := by
  cases ht : S.top <;>
    simp [Pack, pack0, pack1, pack2, pack3, ht]
  rw [or_comm]
  simp only [or_assoc]

theorem packed (hl : Legal S) : Represents S (Pack S) := by
  have different (p q : Cell Y) (h : p=q) : p.toLeft.card = q.toLeft.card := h ▸ rfl
  refine ⟨hl,?_,?_,?_,?_,?_⟩
  · intro p hp
    rcases (memPack S p).mp hp with ⟨Q,hq,rfl⟩|⟨e,he,i,_,rfl⟩|⟨v,j,_,rfl⟩|⟨_,rfl⟩
    · exact (szero Q).trans (hl Q hq)
    · simp [he]
    · exact stwo _ _
    · exact sthree
  · intro Q hQ
    rw [memPack]
    constructor
    · rintro (⟨T,hT,h⟩|⟨e,he,i,_,h⟩|⟨v,j,_,h⟩|⟨_,h⟩)
      · rwa [← zero_eq.mp h]
      all_goals have := different _ _ h; simp at this
    · exact fun h ↦ Or.inl ⟨_,h,rfl⟩
  · intro e he i
    rw [memPack]
    constructor
    · rintro (⟨T,_,h⟩|⟨f,_,j,hj,h⟩|⟨v,j,_,h⟩|⟨_,h⟩)
      · have := different _ _ h; simp at this
      · obtain ⟨rfl,rfl⟩ := one_eq.mp h
        exact hj
      all_goals have := different _ _ h; simp at this
    · exact fun h ↦ Or.inr (Or.inl ⟨_,he,_,h,rfl⟩)
  · intro v j
    rw [memPack]
    constructor
    · rintro (⟨T,_,h⟩|⟨f,_,i,_,h⟩|⟨w,k,hk,h⟩|⟨_,h⟩)
      · have := different _ _ h; simp at this
      · have := different _ _ h; simp at this
      · obtain ⟨rfl,rfl⟩ := two_eq.mp h
        exact hk
      · have := different _ _ h; simp at this
    · exact fun h ↦ Or.inr (Or.inr (Or.inl ⟨_,_,h,rfl⟩))
  · rw [memPack]
    constructor
    · rintro (⟨T,_,h⟩|⟨f,_,i,_,h⟩|⟨w,k,_,h⟩|⟨hs,_⟩)
      case inr.inr.inr => exact hs
      all_goals have := different _ _ h; simp at this
    · exact fun h ↦ Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))

theorem pack_eq {D : Finset (Cell Y)} (r : Represents S D) : Pack S = D := by
  have f := packed S r.legal
  ext p
  by_cases h : p.card = 3
  · rcases classify h with ⟨Q,hq,rfl⟩|⟨i,e,he,rfl⟩|⟨j,v,rfl⟩|rfl
    · rw [f.right Q hq, r.right Q hq]
    · rw [f.first e he, r.first e he]
    · rw [f.second v j, r.second v j]
    · rw [f.last, r.last]
  · exact iff_of_false (fun hp ↦ h (f.valid p hp)) (fun hp ↦ h (r.valid p hp))


omit [Fintype Y] in
lemma pack0_card : (pack0 S).card = S.right.card := by
  exact card_image_of_injective _ (fun _ _ h ↦ zero_eq.mp h)

lemma pack1_card : (pack1 S).card = ∑ e ∈ pairs univ, (S.A e).card := by
  unfold pack1
  rw [card_biUnion]
  · exact sum_congr rfl fun e _ ↦
      card_image_of_injective _ (fun _ _ h ↦ (one_eq.mp h).1)
  · intro e _ f _ hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,hx⟩ := mem_image.mp hq
    exact hne (one_eq.mp hx).2.symm

lemma pack2_card : (pack2 S).card = ∑ v, (S.B v).card := by
  unfold pack2
  rw [card_biUnion]
  · exact sum_congr rfl fun v _ ↦
      card_image_of_injective _ (fun _ _ h ↦ (two_eq.mp h).1)
  · intro v _ w _ hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,hx⟩ := mem_image.mp hq
    exact hne (two_eq.mp hx).2.symm

omit [Fintype Y] [DecidableEq Y] in
lemma pack3_card : (pack3 S).card = S.top.toNat := by
  cases h : S.top <;> simp [pack3,h]

theorem pack_card : (Pack S).card = cost S := by
  have l0 (p) (h : p ∈ pack0 S) : p.toLeft.card = 0 := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact lzero _
  have l1 (p) (h : p ∈ pack1 S) : p.toLeft.card = 1 := by
    obtain ⟨e,_,he⟩ := mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact lone _ _
  have l2 (p) (h : p ∈ pack2 S) : p.toLeft.card = 2 := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ltwo _ _
  have l3 (p) (h : p ∈ pack3 S) : p.toLeft.card = 3 := by
    cases ht : S.top <;> simp [pack3, ht] at h
    exact h.symm ▸ lthree
  have h01 : Disjoint (pack0 S) (pack1 S) :=
    disjoint_left.mpr fun {p} hx hy ↦ by have := l0 p hx; have := l1 p hy; omega
  have h2 : Disjoint (pack0 S ∪ pack1 S) (pack2 S) := by
    apply disjoint_left.mpr
    intro p hx hy
    have := l2 p hy
    rcases mem_union.mp hx with h|h
    · have := l0 p h; omega
    · have := l1 p h; omega
  have h3 : Disjoint (pack0 S ∪ pack1 S ∪ pack2 S) (pack3 S) := by
    apply disjoint_left.mpr
    intro p hx hy
    have := l3 p hy
    simp only [mem_union] at hx
    rcases hx with (h|h)|h
    · have := l0 p h; omega
    · have := l1 p h; omega
    · have := l2 p h; omega
  rw [Pack, card_union_of_disjoint h3, card_union_of_disjoint h2, card_union_of_disjoint h01,
    pack0_card, pack1_card, pack2_card, pack3_card, cost]

theorem pull_cost {D : Finset (Cell Y)} (h : Dominates D) : cost (Pull D) = D.card := by
  rw [← pack_card, pack_eq _ (pulled h)]

end Token47
