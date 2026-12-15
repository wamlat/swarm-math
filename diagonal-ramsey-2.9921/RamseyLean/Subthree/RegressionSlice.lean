import Subthree.SliceBudget

/-! Specialize the single-block estimate to a spectral interval of a fitted family. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable (f : Fitted μ x J n r D B ε H K₁ ξ)

def momentPrice (q H : ℝ) := fourthPrice q*H^4

lemma moment_price (hq : 0 < q) (H : ℝ) : 0 ≤ momentPrice q H :=
  mul_nonneg (fourthPrice_pos hq).le (by positivity)

lemma fit_fourth (hx : Projected μ x n q) (hh : 0 < H) :
    Fourth μ f.w n (momentPrice q H) := by
  obtain ⟨A,ha,he⟩ := f.regression.image
  rw [he]
  exact fourth_image hx ha hh

lemma fit_array (hh : 0 < H) :
    ‖array μ f.w‖^2 ≤ (H^2)^4*D^2 := by
  obtain ⟨A,ha,he⟩ := f.regression.image
  rw [he,array_norm]
  exact (image_moment ha hh μ x 4).trans
    (mul_le_mul_of_nonneg_left f.detection.prior.fourth (by positivity))

variable [DecidableEq I] [DecidableEq J]

lemma sample_of_slice (j : Fin f.m) (s : Spectrum (f.matrix j) 1) (hd : 0 < d) :
    Sample μ f.w (f.v j) (f.e j) (f.matrix j*sliceProj s (interval d)) n D B d :=
  ⟨f.detection.prior.power,zero_le_one.trans f.detection.prior.unit,hd,
    ⟨_,f.regression.iso⟩,f.detection.first.size j,f.detection.last.size j,
    f.detection.first.variance j,f.detection.last.variance j,
    ⟨_,slice_projection s (interval d),rfl⟩,slice_op s (by positivity) fun _ hi => hi.2⟩

lemma slice_estimate (j : Fin f.m) (s : Spectrum (f.matrix j) 1) (hk : 0 < k)
    (hx : Projected μ x n q) (hh : 0 < H) (ha : 0 < a) (ha' : a ≤ 1)
    (hv : scale n k ≤ a^64) :
    sliceMass s (interval k) ≤ a*n*(blockPrice D B (momentPrice q H)+
      B^8*(n/k)*‖array μ f.w*sliceProj s (interval k)‖^2) := by
  have hs := slice_projection s (interval k)
  rw [← slice_mass]
  exact (sample_of_slice f j s (by positivity)).estimate hs
    (by rw [Matrix.mul_assoc,hs.square]) (fit_fourth f hx hh)
    (moment_price hx.positive H) ha ha' hv


end Middle

end Localize

end Residual

end Subthree.Frob
