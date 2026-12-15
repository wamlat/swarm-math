import Subthree.CutInverse

/-! Multiplication by the restricted inverse recovers the two selected spectral projections. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : Matrix (I × K) J ℝ} {G : Matrix U (L × V) ℝ} {D : Matrix L K ℝ}

variable [DecidableEq I] [DecidableEq J]
  {A : Matrix I J ℝ} (e : Spectrum A 1)

lemma inverse_face (ha : 0 < a) (x : ℝ) :
    restricted a x * x = sharp (a^2) x := by
  unfold restricted sharp
  split
  · next hx => exact div_mul_cancel₀ _ ((sq_pos_of_pos ha).trans hx).ne'
  simp

lemma inverse_right (ha : 0 < a) : A * inverse e a = e.E (a^2) := by
  rw [inverse,Matrix.transpose_mul,Axes.symm,← Matrix.mul_assoc,← one_smul ℝ
    (A * e.q.mat _ * Aᵀ),← e.transfer (restricted a)]
  simp only [inverse_face ha,Spectrum.E]

def dual : Spectrum Aᵀ 1 :=
  ⟨e.q,e.p,e.e,e.d,by rw [Matrix.transpose_transpose]; exact e.col,
    by rw [Matrix.transpose_transpose]; exact e.row,e.en,e.dn⟩

lemma inverse_left (ha : 0 < a) : inverse e a * A = (dual e).E (a^2) := by
  rw [inverse,Matrix.transpose_mul,Axes.symm,Matrix.mul_assoc,
    ← one_smul ℝ (Aᵀ*A),← e.col,← e.q.mul]
  simp only [inverse_face ha,Spectrum.E,dual]

end Trim

end Residual

end Subthree.Frob
