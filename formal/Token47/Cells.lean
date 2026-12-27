import Token47.Move

/-! Mutually exclusive descriptions of unordered triples, and consecutive incidences. -/
open Finset
namespace Token47
variable {Y : Type}

def pairs (U : Finset Y) := U.powersetCard 2
def triples (U : Finset Y) := U.powersetCard 3

@[simp] lemma mem_pairs {e U : Finset Y} : e ∈ pairs U ↔ e ⊆ U ∧ e.card = 2 :=
  mem_powersetCard
@[simp] lemma mem_triples {Q U : Finset Y} : Q ∈ triples U ↔ Q ⊆ U ∧ Q.card = 3 :=
  mem_powersetCard
@[simp] theorem sizePairs (U : Finset Y) : (pairs U).card = P U.card := by
  rw [pairs, card_powersetCard, Nat.choose_two_right, P]

def exceptL (i : Left) : Finset Left := univ.erase i

@[simp] lemma omit_card (i : Left) : (exceptL i).card = 2 := by
  simp [exceptL, card_erase_of_mem, Left]

@[simp] lemma mem_omit {i j : Left} : i ∈ exceptL j ↔ i ≠ j := by simp [exceptL]
@[simp] lemma omit_eq {i j : Left} : exceptL i = exceptL j ↔ i = j := by
  constructor
  · intro h
    by_contra hn
    have ht := mem_omit.mpr hn
    rw [← h, mem_omit] at ht
    exact ht rfl
  · exact congrArg _

def zero (Q : Finset Y) : Cell Y := (∅ : Finset Left).disjSum Q
def one (i : Left) (e : Finset Y) : Cell Y := ({i} : Finset Left).disjSum e
def two (j : Left) (v : Y) : Cell Y := (exceptL j).disjSum {v}
def three (Y : Type) : Cell Y := (univ : Finset Left).disjSum ∅

@[simp] lemma zero_eq {Q R : Finset Y} : zero Q = zero R ↔ Q = R := by
  simp [-Finset.empty_disjSum, zero, disjSum_inj]
@[simp] lemma one_eq {i j : Left} {e f : Finset Y} :
    one i e = one j f ↔ i=j ∧ e=f := by simp [one, disjSum_inj]
@[simp] lemma two_eq {i j : Left} {v w : Y} :
    two i v = two j w ↔ i=j ∧ v=w := by simp [two, disjSum_inj]

@[simp] lemma lzero (Q : Finset Y) : (zero Q).toLeft.card = 0 := by simp [-Finset.empty_disjSum, zero]
@[simp] lemma lone (i : Left) (e : Finset Y) : (one i e).toLeft.card = 1 := by simp [one]
@[simp] lemma ltwo (j : Left) (v : Y) : (two j v).toLeft.card = 2 := by simp [two]
@[simp] lemma lthree : (three Y).toLeft.card = 3 := by simp [-Finset.disjSum_empty, three, Left]
@[simp] lemma szero (Q : Finset Y) : (zero Q).card = Q.card := by simp [-Finset.empty_disjSum, zero]
@[simp] lemma sone (i : Left) (e : Finset Y) : (one i e).card = 1+e.card := by simp [one]
@[simp] lemma stwo (j : Left) (v : Y) : (two j v).card = 3 := by simp [two]
@[simp] lemma sthree : (three Y).card = 3 := by simp [-Finset.disjSum_empty, three, Left]

theorem classify {p : Cell Y} (hp : p.card = 3) :
    (∃ Q, Q.card = 3 ∧ p = zero Q) ∨
    (∃ i e, e.card = 2 ∧ p = one i e) ∨
    (∃ j v, p = two j v) ∨ p = three Y := by
  have ht : p.toLeft.card + p.toRight.card = 3 :=
    (card_toLeft_add_card_toRight (u:=p)).trans hp
  have he : p.toLeft.disjSum p.toRight = p := toLeft_disjSum_toRight
  rcases (show p.toLeft.card = 0 ∨ p.toLeft.card = 1 ∨ p.toLeft.card = 2 ∨
      p.toLeft.card = 3 by omega) with h|h|h|h
  · exact Or.inl ⟨p.toRight, by omega, by rw [← he, zero, card_eq_zero.mp h, toRight_disjSum]⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact Or.inr (Or.inl ⟨i,p.toRight,by omega, by rw [← he, one, hi, toRight_disjSum]⟩)
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show p.toRight.card=1 by omega)
    have hu : (univ \ p.toLeft).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), h]
      rfl
    obtain ⟨i,hi⟩ := card_eq_one.mp hu
    have hx : p.toLeft = exceptL i := by
      ext a
      rw [mem_omit]
      have hix : (a ∈ univ \ p.toLeft) ↔ a ∈ ({i} : Finset Left) := by rw [hi]
      simp at hix
      rw [mem_toLeft]
      tauto
    exact Or.inr (Or.inr (Or.inl ⟨i,v,by rw [← he, two, hx, hv]⟩))
  · have hu := (card_eq_iff_eq_univ p.toLeft).mp (by simpa [Left] using h)
    have hz : p.toRight = ∅ := card_eq_zero.mp (by omega)
    exact Or.inr (Or.inr (Or.inr (by rw [← he, three, hu, hz])))

variable [DecidableEq Y]
theorem gap {p q : Cell Y} (h : Adj p q) :
    p.toLeft.card+1=q.toLeft.card ∨ q.toLeft.card+1=p.toLeft.card :=
  (adjSides.mp h).1.imp (fun r ↦ r.2) (fun r ↦ r.2)

theorem step01 {Q e : Finset Y} {i : Left} (hq : Q.card = 3) (he : e.card = 2) :
    Adj (zero Q) (one i e) ↔ e ⊆ Q := by
  simp [-Finset.disjSum_empty, -Finset.empty_disjSum, adjSides, Up, zero, one, hq, he]

theorem step12 {e : Finset Y} {v : Y} {i j : Left} (he : e.card = 2) :
    Adj (one i e) (two j v) ↔ v ∈ e ∧ i ≠ j := by
  simp [-Finset.disjSum_empty, -Finset.empty_disjSum, adjSides, Up, one, two, he, and_comm]

theorem step23 (j : Left) (v : Y) : Adj (two j v) (three Y) := by
  simp [-Finset.disjSum_empty, -Finset.empty_disjSum, adjSides, Up, two, three, Left]

end Token47
