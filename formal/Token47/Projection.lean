import Token47.Packing
import Token47.Seven

/-! The same selected configuration is used in every count. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y]

def holes (S : Pick Y) := (pairs (univ : Finset Y)).filter (fun e ↦ (S.A e).card=0)
def zeros (S : Pick Y) := (univ : Finset Y).filter (fun v ↦ (S.B v).card=0)
def heavy (S : Pick Y) := (univ : Finset Y).filter (fun v ↦ 2 ≤ (S.B v).card)
def extra (S : Pick Y) := ∑ e ∈ pairs univ, ((S.A e).card-1)
def doubleExtra (S : Pick Y) := ∑ v, ((S.B v).card-1)
def inner (S : Pick Y) := within S.right (zeros S)
def deep (S : Pick Y) := within (holes S) (zeros S)
def forced (S : Pick Y) := triangles univ (holes S)

variable {S : Pick Y}

omit [DecidableEq Y] in
@[simp] lemma hole_iff {e : Finset Y} : e ∈ holes S ↔ e.card=2 ∧ S.A e=∅ := by
  simp [holes]
omit [DecidableEq Y] in
@[simp] lemma zero_iff {v : Y} : v ∈ zeros S ↔ S.B v = ∅ := by simp [zeros]
omit [DecidableEq Y] in
@[simp] lemma heavy_iff {v : Y} : v ∈ heavy S ↔ 2 ≤ (S.B v).card := by simp [heavy]

omit [DecidableEq Y] in
lemma holes_sub (S : Pick Y) : holes S ⊆ pairs univ := filter_subset _ _
lemma deep_sub (S : Pick Y) : deep S ⊆ pairs (zeros S) := restrictPairs (holes_sub S)
lemma inner_sub (S : Pick Y) : inner S ⊆ S.right := within_sub _ _

lemma extraCount {A : Type} (F : Finset A) (f : A → ℕ) :
    (∑ e ∈ F, f e) + (F.filter fun e ↦ f e=0).card =
      F.card + ∑ e ∈ F, (f e - 1) := by
  have h : (∑ e ∈ F, (f e + if f e=0 then 1 else 0)) =
      ∑ e ∈ F, (1 + (f e - 1)) := by
    refine sum_congr rfl (fun e _ ↦ ?_)
    split <;> omega
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at h
  simpa using h

omit [DecidableEq Y] in
theorem costIdentity (S : Pick Y) : cost S + (holes S).card + (zeros S).card =
    P (Fintype.card Y) + Fintype.card Y + S.right.card + extra S + doubleExtra S +
      S.top.toNat := by
  have h1 := extraCount (pairs (univ : Finset Y)) (fun e ↦ (S.A e).card)
  have h2 := extraCount (univ : Finset Y) (fun v ↦ (S.B v).card)
  rw [sizePairs,card_univ] at h1
  rw [card_univ] at h2
  unfold cost holes zeros extra doubleExtra
  omega

omit [DecidableEq Y] in
theorem heavy_le (S : Pick Y) : (heavy S).card ≤ doubleExtra S := by
  have h : (∑ v : Y, if 2 ≤ (S.B v).card then 1 else 0) ≤ doubleExtra S := by
    exact sum_le_sum fun v _ ↦ by split <;> omega
  rw [← sum_filter] at h
  simpa [heavy] using h

omit [DecidableEq Y] in
lemma allZeroTop (h : Covers S) (hz : (zeros S).card = Fintype.card Y) :
    S.top.toNat = 1 := by
  rcases h.last with ht|⟨v,hv⟩
  · rw [ht]; rfl
  · have hv' : v ∈ zeros S := by rw [(card_eq_iff_eq_univ _).mp hz]; simp
    exact False.elim (hv.ne_empty (zero_iff.mp hv'))

theorem forced_sub (h : Covers S) : forced S ⊆ S.right := by
  intro Q hQ
  obtain ⟨⟨_,hc⟩,hp⟩ := mem_triangles.mp hQ
  rcases h.right Q hc with hq|⟨e,he,ha⟩
  · exact hq
  · exact False.elim (ha.ne_empty (hole_iff.mp (hp he)).2)

theorem induced_forced (h : Covers S) (U : Finset Y) :
    triangles U (within (holes S) U) ⊆ within S.right U := by
  intro Q hQ
  obtain ⟨⟨hs,hc⟩,hp⟩ := mem_triangles.mp hQ
  exact mem_within.mpr ⟨forced_sub h (mem_triangles.mpr
    ⟨⟨subset_univ _,hc⟩,hp.trans (within_sub _ _)⟩),hs⟩

omit [DecidableEq Y] in
theorem saturated (h : Covers S) {e : Finset Y} (he : e ∈ pairs (zeros S))
    (hn : ¬∃ Q ∈ S.right, e ⊆ Q) : S.A e = univ := by
  obtain ⟨hs,hc⟩ := mem_pairs.mp he
  apply eq_univ_of_forall
  intro i
  rcases h.first e hc i with hi|hq|⟨v,hv,j,hj,_⟩
  · exact hi
  · exact False.elim (hn hq)
  · rw [zero_iff.mp (hs hv)] at hj
    simp at hj

lemma smallLabel (B : Finset Left) (hb : B.card < 2) : ∃ i : Left, ∀ j ∈ B, i=j := by
  by_cases he : B.Nonempty
  · obtain ⟨i,hi⟩ := he
    exact ⟨i,fun j hj ↦ card_le_one.mp (by omega : B.card ≤ 1) i hi j hj⟩
  · exact ⟨0,fun j hj ↦ False.elim (he ⟨j,hj⟩)⟩

theorem crossWitness (h : Covers S) {v w : Y} (hv : v ∈ zeros S)
    (hw : w ∉ heavy S) (he : ({v,w} : Finset Y) ∈ holes S) :
    ∃ Q ∈ S.right, ({v,w} : Finset Y) ⊆ Q := by
  obtain ⟨hc,ha⟩ := hole_iff.mp he
  obtain ⟨i,hi⟩ := smallLabel (S.B w) (lt_of_not_ge (mt heavy_iff.mpr hw))
  rcases h.first {v,w} hc i with hs|hr|⟨y,hy,j,hj,hn⟩
  · simp [ha] at hs
  · exact hr
  · simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · rw [zero_iff.mp hv] at hj
      simp at hj
    · exact False.elim (hn (hi j hj))

end Token47
