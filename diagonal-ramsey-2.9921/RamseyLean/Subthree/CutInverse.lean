import Subthree.OppositeAction

/-! An inverse restricted to the singular directions above a threshold has norm at most its reciprocal. -/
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

def restricted (a x : ℝ) := sharp (a^2) x / x

lemma restricted_sq (ha : 0 < a) (x : ℝ) :
    |(restricted a x)^2*x| ≤ (a⁻¹)^2 := by
  unfold restricted sharp
  split
  · next h =>
      have hx := lt_trans (sq_pos_of_pos ha) h
      rw [one_div,inv_pow,abs_of_pos (by positivity),inv_pow]
      have hh : (x^2)⁻¹*x = x⁻¹ := by field_simp
      rw [hh]
      exact (inv_le_inv₀ hx (sq_pos_of_pos ha)).mpr h.le
  simp [sq_nonneg]

def inverse (a : ℝ) := (A * e.q.mat (fun j => restricted a (e.e j)))ᵀ

lemma inverse_op (ha : 0 < a) : Op (inverse e a) a⁻¹ := by
  let v := fun j => restricted a (e.e j)
  have ht : Op ((A*e.q.mat v)ᵀ*(A*e.q.mat v)) ((a⁻¹)^2) := by
    rw [← one_smul ℝ ((A*e.q.mat v)ᵀ*(A*e.q.mat v)),e.col_sandwich]
    exact e.q.operator (sq_nonneg _) (fun j => restricted_sq ha _)
  have hb : Op (A*e.q.mat v) (√((a⁻¹)^2)) := Op.of_gram (sq_nonneg _) ht
  rw [Real.sqrt_sq (inv_pos.mpr ha).le] at hb
  intro _ _ X
  exact Op.transpose hb (inv_pos.mpr ha).le X

end Trim

end Residual

end Subthree.Frob
