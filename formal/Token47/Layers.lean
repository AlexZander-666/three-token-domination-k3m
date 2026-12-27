import Token47.Cells

/-! Closed domination in the original graph is equivalent to four explicit conditions. -/
open Finset
namespace Token47

structure Pick (Y : Type) where
  right : Finset (Finset Y)
  A : Finset Y → Finset Left
  B : Y → Finset Left
  top : Bool

variable {Y : Type} [DecidableEq Y]

def Legal (S : Pick Y) : Prop := ∀ Q ∈ S.right, Q.card = 3

/-- A double-left configuration is indexed by the one missing label. -/
structure Covers (S : Pick Y) : Prop where
  right : ∀ Q : Finset Y, Q.card = 3 →
    Q ∈ S.right ∨ ∃ e ∈ pairs Q, (S.A e).Nonempty
  first : ∀ e : Finset Y, e.card = 2 → ∀ i : Left,
    i ∈ S.A e ∨ (∃ Q ∈ S.right, e ⊆ Q) ∨ ∃ v ∈ e, ∃ j ∈ S.B v, i ≠ j
  second : ∀ (v : Y) (j : Left), j ∈ S.B v ∨ S.top = true ∨
    ∃ e : Finset Y, e.card = 2 ∧ v ∈ e ∧ ∃ i ∈ S.A e, i ≠ j
  last : S.top = true ∨ ∃ v, (S.B v).Nonempty

structure Represents (S : Pick Y) (D : Finset (Cell Y)) : Prop where
  legal : Legal S
  valid : ∀ p ∈ D, p.card = 3
  right : ∀ Q : Finset Y, Q.card = 3 → (zero Q ∈ D ↔ Q ∈ S.right)
  first : ∀ e : Finset Y, e.card = 2 → ∀ i, one i e ∈ D ↔ i ∈ S.A e
  second : ∀ v j, two j v ∈ D ↔ j ∈ S.B v
  last : three Y ∈ D ↔ S.top = true

variable {S : Pick Y} {D : Finset (Cell Y)}

theorem toLayers (r : Represents S D) (h : Dominates D) : Covers S := by
  constructor
  · intro Q hq
    rcases h.2 (zero Q) (by simp [hq]) with hp|⟨p,hp,hap⟩
    · exact Or.inl ((r.right Q hq).mp hp)
    have g := gap hap
    rcases classify (r.valid p hp) with ⟨R,_,rfl⟩|⟨i,e,he,rfl⟩|⟨j,v,rfl⟩|rfl
    · simp at g
    · exact Or.inr ⟨e,mem_pairs.mpr ⟨(step01 hq he).mp hap,he⟩,i,(r.first e he i).mp hp⟩
    · simp at g
    · simp at g
  · intro e he i
    rcases h.2 (one i e) (by simp [he]) with hp|⟨p,hp,hap⟩
    · exact Or.inl ((r.first e he i).mp hp)
    have g := gap hap
    rcases classify (r.valid p hp) with ⟨Q,hq,rfl⟩|⟨j,f,_,rfl⟩|⟨j,v,rfl⟩|rfl
    · exact Or.inr (Or.inl ⟨Q, (r.right Q hq).mp hp,
        (step01 hq he).mp ((adjComm _ _).mp hap)⟩)
    · simp at g
    · obtain ⟨hv,hi⟩ := (step12 he).mp hap
      exact Or.inr (Or.inr ⟨v,hv,j,(r.second v j).mp hp,hi⟩)
    · simp at g
  · intro v j
    rcases h.2 (two j v) (stwo _ _) with hp|⟨p,hp,hap⟩
    · exact Or.inl ((r.second v j).mp hp)
    have g := gap hap
    rcases classify (r.valid p hp) with ⟨Q,_,rfl⟩|⟨i,e,he,rfl⟩|⟨k,w,rfl⟩|rfl
    · simp at g
    · obtain ⟨hv,hi⟩ := (step12 he).mp ((adjComm _ _).mp hap)
      exact Or.inr (Or.inr ⟨e,he,hv,i,(r.first e he i).mp hp,hi⟩)
    · simp at g
    · exact Or.inr (Or.inl (r.last.mp hp))
  · rcases h.2 (three Y) sthree with hp|⟨p,hp,hap⟩
    · exact Or.inl (r.last.mp hp)
    have g := gap hap
    rcases classify (r.valid p hp) with ⟨Q,_,rfl⟩|⟨i,e,_,rfl⟩|⟨k,w,rfl⟩|rfl
    · simp at g
    · simp at g
    · exact Or.inr ⟨w,k,(r.second w k).mp hp⟩
    · simp at g

theorem fromLayers (r : Represents S D) (h : Covers S) : Dominates D := by
  refine ⟨r.valid, ?_⟩
  intro p hp
  rcases classify hp with ⟨Q,hq,rfl⟩|⟨i,e,he,rfl⟩|⟨j,v,rfl⟩|rfl
  · rcases h.right Q hq with hs|⟨e,hpair,i,hi⟩
    · exact Or.inl ((r.right Q hq).mpr hs)
    · obtain ⟨hsub,he⟩ := mem_pairs.mp hpair
      exact Or.inr ⟨_,(r.first e he i).mpr hi,(step01 hq he).mpr hsub⟩
  · rcases h.first e he i with hs|⟨Q,hQ,hsub⟩|⟨v,hv,j,hj,hi⟩
    · exact Or.inl ((r.first e he i).mpr hs)
    · have hq := r.legal Q hQ
      exact Or.inr ⟨_,(r.right Q hq).mpr hQ,(adjComm _ _).mpr ((step01 hq he).mpr hsub)⟩
    · exact Or.inr ⟨_,(r.second v j).mpr hj,(step12 he).mpr ⟨hv,hi⟩⟩
  · rcases h.second v j with hj|hx|⟨e,he,hv,i,hi,hn⟩
    · exact Or.inl ((r.second v j).mpr hj)
    · exact Or.inr ⟨_,r.last.mpr hx,step23 j v⟩
    · exact Or.inr ⟨_,(r.first e he i).mpr hi,
        (adjComm _ _).mpr ((step12 he).mpr ⟨hv,hn⟩)⟩
  · rcases h.last with hx|⟨v,j,hj⟩
    · exact Or.inl (r.last.mpr hx)
    · exact Or.inr ⟨_,(r.second v j).mpr hj,(adjComm _ _).mpr (step23 j v)⟩

theorem layers_iff (r : Represents S D) : Dominates D ↔ Covers S :=
  ⟨toLayers r, fromLayers r⟩

end Token47
