import Token47.LastRows
import Token47.SmallSets

/-! The original, unconditional minimum over every unordered three-token configuration. -/
open Finset
namespace Token47
variable {Y : Type} [DecidableEq Y] [Fintype Y] {S : Pick Y}

theorem toLedger (l : Legal S) (h : Covers S) (hm : 3 ≤ Fintype.card Y) :
    Ledger (Fintype.card Y) (zeros S).card (doubleExtra S) S.top.toNat
      S.right.card (inner S).card (extra S) (holes S).card (deep S).card (forced S).card where
  zle := card_le_univ _
  hle := by
    have ht := card_le_card (holes_sub S)
    rw [sizePairs,card_univ] at ht
    exact ht
  cle := by cases ht : S.top <;> decide
  allZ := allZeroTop h
  ule := card_le_card (inner_sub S)
  force := card_le_card (forced_sub h)
  bound := by
    have ht := trianglesBound (holes_sub S)
    rw [card_univ] at ht
    exact ht
  strict7 := fun h7 h14 ↦ strictSeven (holes_sub S) ((card_univ.trans h7)) h14
  inside := by
    have ht := trianglesBound (deep_sub S)
    have hf : (triangles (zeros S) (deep S)).card ≤ (inner S).card :=
      card_le_card (induced_forced h _)
    omega
  ale := by
    have ht := card_le_card (deep_sub S)
    rw [sizePairs] at ht
    exact ht
  pair := pairBound l h
  nonEdge := nonEdgeBound l h
  cut := cutBound l h
  mixed := fun hc ↦ mixedBound h hc hm
  localCount := localBound l h
  six := excludeSix l h
  seven := excludeSeven h

theorem lowerGeneral (hm : 3 ≤ Fintype.card Y) (D : Finset (Cell Y)) (h : Dominates D) :
    answer (Fintype.card Y) ≤ D.card := by
  have r := pulled h
  have L := toLedger r.legal (toLayers r h) hm
  have hl := ledgerLower L hm
  have hc := costIdentity (Pull D)
  rw [pull_cost h] at hc
  omega

theorem lower (m : ℕ) (hm : 3 ≤ m) (D : Finset (Cell (Fin m))) (h : Dominates D) :
    answer m ≤ D.card := by
  simpa using lowerGeneral (Y:=Fin m) (by simpa using hm) D h

theorem exact_all (m : ℕ) (hm : 3 ≤ m) : Exact m :=
  ⟨upper m hm,lower m hm⟩

end Token47
