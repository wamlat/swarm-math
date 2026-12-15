import Subthree.CropLoss

/-! Transfer a uniform regular test to the entire high covariance subspace. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

def RegularTest (μ : Weights W) (x : W → Vec I) (n B M ε : ℝ) :=
  ∀ {J : Type} [Fintype J] (y : W → Vec J),
    Quad.Fit μ y n B M → n*kernelPair μ x y ≤ ε

lemma projected_test (ht : RegularTest μ x n B M ε)
    (hn : 0 < n) (hb : 0 ≤ B) (hf : n^2*gramMoment μ x 4 ≤ M)
    (hp : IsProj P) : n*gramMoment μ (crop (projectRows P x) B) 2 ≤ ε := by
  classical
  have hm : n^2*gramMoment μ (projectRows P x) 4 ≤ M :=
    (mul_le_mul_of_nonneg_left (compressed_moments hp.bound μ x 4) (sq_nonneg _)).trans hf
  have hg := ht _ (crop_fit hn hb hm)
  rw [pair_split hp] at hg
  rw [crop_pair]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kernelPair_nonneg _ _ _))
    hn.le).trans hg

lemma projected_energy (ht : RegularTest μ x n B M ε) (hn : 0 < n) (hb : 0 < B)
    (hf : n^2*gramMoment μ x 4 ≤ M) (hp : IsProj P)
    (hl : μ.mean (fun i => ‖P*x i‖^2) ≤ D) :
    n*gramMoment μ (projectRows P x) 2 ≤ ε+(M+2*D)/B := by
  have hm : n^2*gramMoment μ (projectRows P x) 4 ≤ M :=
    (mul_le_mul_of_nonneg_left (compressed_moments hp.bound μ x 4) (sq_nonneg _)).trans hf
  have he := crop_loss μ (projectRows P x) n hb.le
  have hh := mul_le_mul_of_nonneg_left (projected_test ht hn hb.le hf hp) hb.le
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add,mul_div_cancel₀ _ hb.ne']
  change μ.mean (fun i => ‖projectRows P x i‖^2) ≤ D at hl
  linarith only [he,hm,hh,hl]


end Localize

end Residual

end Subthree.Frob
