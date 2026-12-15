import Subthree.SlicePair

/-! Doubling the lower parameter absorbs the trace term in the mass of the smaller Gram matrix. -/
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

variable [DecidableEq J] {δ' ρ n₀ : ℝ}

theorem slice_transfer (hn : 0 < n) (hd : 0 < δ) (he : 0 ≤ δ')
    (h : (Matrix.of (kernel x) - Matrix.of (kernel y)).PosSemidef) (μ : Weights W) (t : ℝ) :
    (slice μ y n (2*t) δ').mass ≤ 2*(slice μ x n t δ).mass +
      4*δ⁻¹*(δ'*gramMoment μ x 4) := by
  let A := sliceMat μ y n (2*t) δ'
  let U := sliceMat μ x n t δ
  have ha : A.PosSemidef := encode_positive μ (kernel_positive _)
  have hs := positive_pair (sqGram_compare (μ := μ) h) ha
  rw [inner_sub_left,sub_nonneg] at hs
  have hp : ⟪sqGram μ y,A⟫ = (slice μ y n (2*t) δ').mass := (slice μ y n (2*t) δ').inner_mass
  have hq : ‖A‖^2 = (slice μ y n (2*t) δ').mass := (slice μ y n (2*t) δ').norm_mass
  have hr : ‖U‖^2 = (slice μ x n t δ).mass := (slice μ x n t δ).norm_mass
  have hk := hs.trans (pair_cover sqGram_positive ha
    (slice_upper he) (cover (μ := μ) (x := x) (t := t) hn hd) (inv_pos.mpr hd).le)
  change ⟪sqGram μ y,A⟫ ≤ (‖A‖^2+‖U‖^2)/2 + t^2/n*A.trace + δ⁻¹*(δ'*‖sqGram μ x‖^2) at hk
  rw [hp,hq,hr,sqGram_norm] at hk
  have hl : t^2/n*A.trace ≤ (slice μ y n (2*t) δ').mass/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    have hh : (2*t)^2*A.trace ≤ n*(slice μ y n (2*t) δ').mass := slice_trace
    linarith only [hh]
  linarith only [hl,hk]

end Band

end Residual

end Subthree.Frob
