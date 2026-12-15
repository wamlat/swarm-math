import Subthree.BiasMultiplicity

/-! A block containing the distinguished count slot is specified by the counts left out and Gaussian slots taken in. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]
variable {s : A → Bool} {r n : ℕ}

variable {p : A → Prop} {D : Finset (Fin r)} {U : Finset (Fin n)}

abbrev Word (r n : ℕ) := Fin (r+1) ⊕ Fin n

def root (r n : ℕ) : Word r n := .inl 0

def pick (D : Finset (Fin r)) (U : Finset (Fin n)) : Word r n → Prop :=
  Sum.elim (Fin.cons True (fun i => i ∉ D)) (fun i => i ∈ U)

lemma picked (D : Finset (Fin r)) (U : Finset (Fin n)) :
    pick D U ∈ choices (root r n) := by
  rw [eligible]
  simp [pick,root]

omit [DecidableEq A] in
lemma mult_rest (s : A → Bool) (p : A → Prop) (j : Bool) :
    mult (remainder s p) j = ∑ a, if ¬p a ∧ s a = j then 1 else 0 := by
  unfold mult remainder subword
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => ¬p a)
    (fun a => s a = j)),Fintype.card_subtype,sum_boole,Nat.cast_id]

lemma skipped (D : Finset (Fin r)) :
    (∑ x, if x ∈ D then (0:ℕ) else 1) = r - D.card := by
  calc
    _ = ∑ x, if x ∈ Dᶜ then 1 else 0 := by simp
    _ = _ := by simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_compl,
      Fintype.card_fin]

lemma picked_true (D : Finset (Fin r)) (U : Finset (Fin n)) :
    mult (subword (tags (r+1) n) (pick D U)) true = r-D.card+1 := by
  rw [mult_sub,Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp [pick,tags,skipped]
  omega

lemma picked_false (D : Finset (Fin r)) (U : Finset (Fin n)) :
    mult (subword (tags (r+1) n) (pick D U)) false = U.card := by
  rw [mult_sub,Fintype.sum_sum_type]
  simp [pick,tags]

lemma left_true (D : Finset (Fin r)) (U : Finset (Fin n)) :
    mult (remainder (tags (r+1) n) (pick D U)) true = D.card := by
  rw [mult_rest,Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp [pick,tags]

lemma left_false (D : Finset (Fin r)) (U : Finset (Fin n)) :
    mult (remainder (tags (r+1) n) (pick D U)) false = n-U.card := by
  rw [mult_rest,Fintype.sum_sum_type]
  simp [pick,tags,skipped]

end Subthree.Frob.Loeb.Bias
