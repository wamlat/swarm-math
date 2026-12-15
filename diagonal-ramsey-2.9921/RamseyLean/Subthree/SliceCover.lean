import Subthree.SliceMatrix

/-! A quadratic majorant for the discarded eigenvalues works on both sides of the interval. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

lemma cover_scalar (hn : 0 < n) (hd : 0 < δ) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ (slice μ x n t δ).keep z*z + (t^2/n)*1 + δ⁻¹*(z*z) := by
  let E := slice μ x n t δ
  have he : 0 ≤ E.keep z*z := by
    rcases E.bit z with h|h <;> simp [h,hz]
  have hl : 0 ≤ (t^2/n)*1 := by positivity
  have hh : 0 ≤ δ⁻¹*(z*z) := by positivity
  by_cases hu : t^2 ≤ n*z
  · by_cases hk : z ≤ δ
    · rw [(keep_slice (μ := μ) (x := x) (n := n) (t := t) (δ := δ) z).2 hu hk,one_mul]
      exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right hh)
    have hv : z ≤ δ⁻¹*(z*z) := by
      rw [le_inv_mul_iff₀ hd]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) hz
    exact hv.trans (le_add_of_nonneg_left (add_nonneg he hl))
  have hv : z ≤ t^2/n*1 := by
    rw [mul_one,le_div_iff₀ hn,mul_comm]
    exact le_of_not_ge hu
  exact (hv.trans (le_add_of_nonneg_left he)).trans (le_add_of_nonneg_right hh)

lemma cover (hn : 0 < n) (hd : 0 < δ) :
    (sliceMat μ x n t δ + (t^2/n) • (1 : Matrix W W ℝ) +
      δ⁻¹ • (sqGram μ x * sqGram μ x) - sqGram μ x).PosSemidef := by
  let E := slice μ x n t δ
  change (encode μ μ (kernel E.z) + (t^2/n) • (1 : Matrix W W ℝ) +
    δ⁻¹ • (sqGram μ x * sqGram μ x) - sqGram μ x).PosSemidef
  rw [E.row_eq,E.sqGram_eq,← E.basis.p.one,← E.basis.p.smul,← E.basis.p.add,
    ← E.basis.p.mul,← E.basis.p.smul,← E.basis.p.add,← E.basis.p.sub]
  exact axes_positive _ fun i => sub_nonneg.mpr
    (cover_scalar (μ := μ) (x := x) (t := t) hn hd (E.basis.dn i))

end Band

end Residual

end Subthree.Frob
