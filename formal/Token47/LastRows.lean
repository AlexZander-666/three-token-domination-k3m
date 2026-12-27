import Token47.Six

/-! If all purchased triples lie in Z, the only heavy vertex needs an independent link. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y] {S : Pick Y}

lemma onlyHeavy (h : Covers S) (hi : S.right = inner S)
    {z v : Y} (hz : z ∈ zeros S) (hv : v ∈ (zeros S)ᶜ)
    (he : ({z,v} : Finset Y) ∈ holes S) : v ∈ heavy S := by
  by_contra hn
  obtain ⟨Q,hQ,hsub⟩ := crossWitness h hz hn he
  rw [hi] at hQ
  exact mem_compl.mp hv ((mem_within.mp hQ).2 (hsub (by simp)))

lemma allInnerFan (h : Covers S) (hi : S.right = inner S)
    (hb : doubleExtra S ≤ 1) (ha : 0 < (across S).card) :
    ∃ v ∈ (zeros S)ᶜ, (across S).card ≤ (linkZ S v).card := by
  obtain ⟨e,he⟩ := card_pos.mp ha
  obtain ⟨z,hz,v,hv,rfl⟩ := acrossRep he
  have hw := onlyHeavy h hi hz hv (mem_boundary.mp he).1
  have hle := card_le_one.mp ((heavy_le S).trans hb)
  refine ⟨v,hv,le_trans ?_ (fanBound S v)⟩
  apply card_le_card
  intro p hp
  obtain ⟨a,ha,b,hb',rfl⟩ := acrossRep hp
  have he' := (mem_boundary.mp hp).1
  have hbe := onlyHeavy h hi ha hb' he'
  rw [hle b hbe v hw] at he' ⊢
  exact inFan ha he'

lemma independentLink (h : Covers S) (hi : S.right = inner S)
    {v : Y} (hv : v ∈ (zeros S)ᶜ) : pairs (linkZ S v) ⊆ pairs (zeros S) \ deep S := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_pairs.mp he
  refine mem_sdiff.mpr ⟨mem_pairs.mpr ⟨hs.trans (linkSub S v),hc⟩,?_⟩
  intro hdeep
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
  have hx := (mem_filter.mp (hs (by simp : x ∈ ({x,y} : Finset Y)))).2
  have hy := (mem_filter.mp (hs (by simp : y ∈ ({x,y} : Finset Y)))).2
  have htr := triFrom (holes_sub S) (mem_within.mp hdeep).1 hx hy
  have hr := forced_sub h htr
  rw [hi] at hr
  exact mem_compl.mp hv ((mem_within.mp hr).2 (by simp))

theorem excludeSeven (h : Covers S) (hm : Fintype.card Y = 7) (hz : (zeros S).card = 5)
    (hb : doubleExtra S = 1) (hh : (holes S).card = 13) (hd : S.right.card = 4)
    (hu : (inner S).card = 4) (ha : 7 ≤ (deep S).card) (ha' : (deep S).card ≤ 8) :
    False := by
  have hi := (eq_of_subset_of_card_le (inner_sub S) (by omega)).symm
  have hfc := farCap S
  norm_num [hm,hz,P] at hfc
  have := holesSplit S
  have h4 : 4 ≤ (across S).card := by omega
  obtain ⟨v,hv,hv'⟩ := allInnerFan h hi hb.le (by omega)
  have hle := card_le_card (independentLink h hi hv)
  have hc := card_sdiff_add_card_eq_card (deep_sub S)
  rw [sizePairs,hz,show P 5=10 from rfl] at hc
  have hx := Nat.choose_le_choose 2 (h4.trans hv')
  rw [Nat.choose_two_right] at hx
  have hlow : 6 ≤ (pairs (linkZ S v)).card := by
    rw [pairs,card_powersetCard]
    exact hx
  omega

end Token47
