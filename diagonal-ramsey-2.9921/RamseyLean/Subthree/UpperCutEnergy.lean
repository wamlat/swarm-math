import Subthree.DirectionalCut

/-! The second Gram moment controls both the energy and dimension of a high spectral projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable [DecidableEq I] [DecidableEq W] (s : Spectrum (analysis μ x)ᵀ 1)

lemma spectrum_second :
    gramMoment μ x 2 = ∑ i, s.d i ^ 2 := by
  rw [← covariance_norm,← s.p.norm_sq,s.row,one_smul,Matrix.transpose_transpose]

lemma upper_energy (b : ℝ) :
    energy μ (fun i => s.E b*x i) = ∑ i, sharp b (s.d i)^2*s.d i := by
  have he := s.row_sandwich (fun i => sharp b (s.d i))
  rw [one_smul] at he
  rw [energy,← analysis_norm,← Matrix.frobenius_norm_transpose (analysis μ _),
    analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← real_inner_self_eq_norm_sq,inner_trace',Spectrum.E,he,s.p.trace]

lemma upper_dimension (b : ℝ) :
    b*(s.E b).trace ≤ energy μ (fun i => s.E b*x i) := by
  rw [upper_energy,Spectrum.E,s.p.trace,mul_sum]
  apply sum_le_sum
  intro i _
  unfold sharp
  split
  · next h => simpa using h.le
  · simp

lemma upper_moment (b : ℝ) :
    b*energy μ (fun i => s.E b*x i) ≤ gramMoment μ x 2 := by
  rw [upper_energy,spectrum_second s,mul_sum]
  apply sum_le_sum
  intro i _
  unfold sharp
  split
  · next h =>
    rw [one_pow,one_mul,sq]
    exact mul_le_mul_of_nonneg_right h.le (s.dn i)
  · simp [sq_nonneg]

lemma upper_card (hb : 0 ≤ b) :
    b^2*(s.E b).trace ≤ gramMoment μ x 2 := by
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (upper_dimension s b) hb).trans (upper_moment s b)

end Slots

end Subthree.Frob
