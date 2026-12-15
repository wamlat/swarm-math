import Subthree.RemainderFlat

/-! Translate the unit vector estimate to a uniform coordinate bound on a projected ball. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

variable [DecidableEq I] {P Q : Matrix I I ℝ}

omit [Fintype W] [DecidableEq I] in
lemma exceed_mono {v w : Vec I} {t s : ℝ}
    (h : ∀ i, t ≤ |⟪v,x i⟫| → s ≤ |⟪w,x i⟫|) (i : W) :
    exceed x t v i ≤ exceed x s w i := by
  unfold exceed
  split
  · next ht => rw [ite_eq_left (h i ht)]
  split <;> norm_num

lemma Good.ball (h : Good μ x n ε δ P) (hn : 0 ≤ n) (he : 0 < ε) (hb : 0 < B)
    {v : Vec I} (hv : ‖v‖ ≤ B) (hf : P*v = v) :
    n*μ.mean (exceed x (ε*B) v) < 2*ε := by
  by_cases hz : v = 0
  · subst v
    have hz : exceed x (ε*B) 0 = fun _ => 0 := by
      funext i
      simp [exceed,not_le.mpr (mul_pos he hb)]
    rw [hz,Weights.mean_const,mul_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hu : P*w = w := by unfold w; rw [Matrix.mul_smul,hf]
  apply lt_of_le_of_lt _ (h.absolute hn le_rfl hw hu)
  apply mul_le_mul_of_nonneg_left _ hn
  apply μ.mean_mono
  apply exceed_mono
  intro i hi
  unfold w
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),le_inv_mul_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_left hv he.le).trans hi

end Flat

end Residual

end Subthree.Frob
