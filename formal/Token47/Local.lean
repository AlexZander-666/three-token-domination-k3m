import Token47.PairBound

/-! Endpoint capacities when no extra single-left labels are paid. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y] {S : Pick Y}

lemma localIncidence (l : Legal S) (h : Covers S) (hr : extra S = 0)
    {v : Y} (hv : v ∈ zeros S) :
    (zeros S).card + (inner S).card ≤ 1 + S.right.card + 2 * deg (inner S) v := by
  let F := through (pairs (zeros S)) v
  let block := fun Q : Finset Y ↦ within F Q
  have cover := countBy F S.right block (by
    intro e he
    obtain ⟨Q,hQ,hs⟩ := noMiss h hr (mem_through.mp he).1
    exact ⟨Q,hQ,mem_within.mpr ⟨he,hs⟩⟩)
  have out : ∑ Q ∈ S.right \ inner S, (block Q).card ≤ (S.right \ inner S).card := by
    calc
      _ ≤ ∑ _Q ∈ S.right \ inner S, 1 := by
        refine sum_le_sum fun Q hQ ↦ ?_
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hQ
        have hsub : ¬ Q ⊆ zeros S := fun hsub ↦ hn (mem_within.mpr ⟨hs,hsub⟩)
        change (within (through _ _) _).card ≤ _
        rw [← through_eq]
        refine (card_le_card (through_sub _ _)).trans ?_
        simpa [hsub] using intCharge (l Q hs) (zeros S)
      _ = _ := by simp
  have ins : ∑ Q ∈ inner S, (block Q).card ≤ 2 * deg (inner S) v := by
    calc
      _ ≤ ∑ Q ∈ inner S, if v ∈ Q then 2 else 0 := by
        refine sum_le_sum fun Q hQ ↦ ?_
        obtain ⟨hs,hsub⟩ := mem_within.mp hQ
        change (within (through _ _) _).card ≤ _
        rw [← through_eq,pairIntersect,inter_eq_left.mpr hsub]
        split
        · next hvQ =>
          change deg (pairs Q) v ≤ _
          rw [pairDegree hvQ,l Q hs]
        · next hvQ =>
          have eq : through (pairs Q) v = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro e he
            obtain ⟨hp,he'⟩ := mem_through.mp he
            exact hvQ ((mem_pairs.mp hp).1 he')
          rw [eq,card_empty]
      _ = _ := by rw [← sum_filter]; simp [deg,through,Nat.mul_comm]
  have a := sum_sdiff (inner_sub S) (f:=fun Q ↦ (block Q).card)
  have b := card_sdiff_add_card_eq_card (inner_sub S)
  have c : F.card = (zeros S).card - 1 := pairDegree hv
  omega

theorem localBound (l : Legal S) (h : Covers S) (hr : extra S = 0) :
    (zeros S).card * (((zeros S).card + (inner S).card - S.right.card)/2) ≤
      3 * (inner S).card := by
  have hsum : ∑ v ∈ zeros S, deg (inner S) v = 3 * (inner S).card :=
    degSum (fun Q hQ ↦ ⟨(mem_within.mp hQ).2,l Q (inner_sub S hQ)⟩)
  rw [← hsum]
  have hi (v : Y) (hv : v ∈ zeros S) :
      ((zeros S).card + (inner S).card - S.right.card)/2 ≤ deg (inner S) v := by
    have := localIncidence l h hr hv
    omega
  simpa using sum_le_sum hi

end Token47
