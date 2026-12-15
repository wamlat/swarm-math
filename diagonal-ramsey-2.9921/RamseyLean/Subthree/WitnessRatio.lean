import Subthree.BulkBiasTop

/-! The exact relation between a restricted neighborhood and the weighted graph matrix holds in both colors. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


lemma arm_ratio {V : Type} [Fintype V] {p r t : ℝ} {n : ℕ}
    (A : Cert.Arm V p r) {v : V} (hv : 0 < A.Δ v) (hn : 0 < (n:ℝ))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, ∀ y, t*(A.H v y/A.ν.mean (A.H v) - 1) =
        a * Subthree.Matrix.L A n v y / n := by
  have hm := A.hp.trans (A.lower hv)
  have h : A.Δ v ≤ A.ν.mean (A.H v) := by
    unfold Cert.Arm.Δ Weights.excess
    linarith only [A.hp,A.bp]
  obtain ⟨ha,hb⟩ := ht
  refine ⟨t * (A.Δ v / A.ν.mean (A.H v)),⟨by positivity,
    (mul_le_of_le_one_right ha ((div_le_one hm).mpr h)).trans hb⟩,fun y => ?_⟩
  rw [Subthree.Matrix.L]
  field_simp

lemma bias_ratio (i : ℕ) (l : Bool) :
    ∃ f : R.Row i → ℝ, (∀ v, f v ∈ Set.Icc (0:ℝ) 1) ∧ ∀ v y, R.bias d.j d.t l i v y =
      f v * (R.x i).entries l v y / (R.pwr i:ℝ) := by
  suffices h : ∀ v, ∃ a ∈ Set.Icc (0:ℝ) 1, ∀ y, R.bias d.j d.t l i v y =
      a * (R.x i).entries l v y / (R.pwr i:ℝ) by
    choose f hf hh using h
    exact ⟨f,hf,hh⟩
  intro v
  have ht := mixing_range d.j l (show d.t ∈ Set.Icc (0:ℝ) 1 from ⟨d.range.1,d.range.2.le⟩)
  obtain ⟨m,rfl⟩ := (R.x i).rows.surjective v
  cases l
  · exact arm_ratio _ ((R.x i).right m) (R.pwr_pos i) ht
  exact arm_ratio _ ((R.x i).left m) (R.pwr_pos i) ht


end DeletionWitness

end Subthree.Run
