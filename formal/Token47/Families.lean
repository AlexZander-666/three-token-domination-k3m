import Token47.Cells
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counting incidences on plain finite sets. -/
open Finset
namespace Token47

variable {A B Y : Type}
lemma transpose (S : Finset A) (T : Finset B) (rel : A → B → Prop)
    [∀ i j, Decidable (rel i j)] (f : A → B → ℕ) :
    (∑ i ∈ S, ∑ j ∈ T with rel i j, f i j) =
      ∑ j ∈ T, ∑ i ∈ S with rel i j, f i j := by
  simp_rw [sum_filter]
  rw [sum_comm]

lemma transposeCard (S : Finset A) (T : Finset B) (rel : A → B → Prop)
    [∀ i j, Decidable (rel i j)] :
    ∑ i ∈ S, (T.filter fun j ↦ rel i j).card =
      ∑ j ∈ T, (S.filter fun i ↦ rel i j).card := by
  simpa using transpose S T rel (fun _ _ ↦ 1)

variable [DecidableEq Y]

def through (F : Finset (Finset Y)) (v : Y) := F.filter (v ∈ ·)
def above (F : Finset (Finset Y)) (e : Finset Y) := F.filter (e ⊆ ·)
def within (F : Finset (Finset Y)) (U : Finset Y) := F.filter (· ⊆ U)
def deg (F : Finset (Finset Y)) (v : Y) := (through F v).card
def codeg (F : Finset (Finset Y)) (e : Finset Y) := (above F e).card
def triangles (V : Finset Y) (E : Finset (Finset Y)) :=
  (triples V).filter fun Q ↦ pairs Q ⊆ E

@[simp] lemma mem_through {F : Finset (Finset Y)} {v : Y} {e : Finset Y} :
    e ∈ through F v ↔ e ∈ F ∧ v ∈ e := mem_filter
@[simp] lemma mem_above {F : Finset (Finset Y)} {p e : Finset Y} :
    e ∈ above F p ↔ e ∈ F ∧ p ⊆ e := mem_filter
@[simp] lemma mem_within {F : Finset (Finset Y)} {p e : Finset Y} :
    e ∈ within F p ↔ e ∈ F ∧ e ⊆ p := mem_filter
@[simp] lemma mem_triangles {V : Finset Y} {E : Finset (Finset Y)} {Q : Finset Y} :
    Q ∈ triangles V E ↔ (Q ⊆ V ∧ Q.card = 3) ∧ pairs Q ⊆ E := by
  rw [triangles,mem_filter,mem_triples]

lemma through_eq {v : Y} {F : Finset (Finset Y)} (U : Finset Y) :
    through (within F U) v = within (through F v) U := by
  ext; simp [and_comm, and_left_comm]

lemma through_sub (F : Finset (Finset Y)) (v : Y) : through F v ⊆ F := filter_subset _ _
lemma within_sub (F : Finset (Finset Y)) (U : Finset Y) : within F U ⊆ F := filter_subset _ _
lemma above_sub (F : Finset (Finset Y)) (e : Finset Y) : above F e ⊆ F := filter_subset _ _

lemma restrictPairs {V U : Finset Y} {E : Finset (Finset Y)}
    (hE : E ⊆ pairs V) : within E U ⊆ pairs U := by
  intro e he
  obtain ⟨h,h'⟩ := mem_within.mp he
  exact mem_pairs.mpr ⟨h',(mem_pairs.mp (hE h)).2⟩

lemma inV {V : Finset Y} {F : Finset (Finset Y)}
    (h : ∀ e ∈ F, e ⊆ V) (f : Y → ℕ) :
    (∑ v ∈ V, deg F v * f v) = ∑ e ∈ F, ∑ v ∈ e, f v := by
  have eq (e : Finset Y) (he : e ∈ F) : V.filter (· ∈ e) = e := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (h e he)]
  calc
    _ = ∑ v ∈ V, ∑ e ∈ F with v ∈ e, f v := by simp [deg,through]
    _ = ∑ e ∈ F, ∑ v ∈ V with v ∈ e, f v := transpose V F (fun v e ↦ v ∈ e) (fun v _ ↦ f v)
    _ = _ := sum_congr rfl fun e he ↦ by rw [eq e he]

lemma degSum {V : Finset Y} {F : Finset (Finset Y)} {k : ℕ}
    (h : ∀ e ∈ F, e ⊆ V ∧ e.card = k) :
    (∑ v ∈ V, deg F v) = k*F.card := by
  have ht := inV (F:=F) (V:=V) (fun e he ↦ (h e he).1) (fun _ ↦ 1)
  simpa using ht.trans (show (∑ e ∈ F, ∑ _v ∈ e, (1:ℕ)) = k * F.card by
    calc
      _ = ∑ _ ∈ F, k := sum_congr rfl fun e he ↦ by simp [(h e he).2]
      _ = _ := by simp [Nat.mul_comm])

lemma codegSum (F T : Finset (Finset Y)) :
    (∑ e ∈ F, codeg T e) = ∑ Q ∈ T, (within F Q).card :=
  transposeCard F T (fun e Q ↦ e ⊆ Q)

lemma triangleWithin {V : Finset Y} {E : Finset (Finset Y)}
    (hE : E ⊆ pairs V) {Q : Finset Y} (hQ : Q ∈ triangles V E) : within E Q = pairs Q := by
  apply Subset.antisymm (restrictPairs hE)
  intro e he
  exact mem_within.mpr ⟨(mem_triangles.mp hQ).2 he,(mem_pairs.mp he).1⟩

lemma triangleSum {V : Finset Y} {E : Finset (Finset Y)} (hE : E ⊆ pairs V) :
    (∑ e ∈ E, codeg (triangles V E) e) = 3*(triangles V E).card := by
  rw [codegSum]
  calc
    _ = ∑ _ ∈ triangles V E, 3 := by
      refine sum_congr rfl fun Q hQ ↦ ?_
      rw [triangleWithin hE hQ,sizePairs,(mem_triangles.mp hQ).1.2]
      rfl
    _ = _ := by simp [Nat.mul_comm]

end Token47
