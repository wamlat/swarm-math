import Subthree.RetentionFeature

/-! Cellwise spectral coordinates for the quadratic array and the full Gaussian remainder at a single positive cutoff. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}

structure Coordinates (D : Split μ A) (y : W → Vec I) (z : W → Vec J) (m : ℕ) (δ : ℝ) where
  size : 0 < (m:ℝ)
  threshold : 0 < δ
  quad : ∀ a, Spectrum (analysis (D.part a) y) (√(m:ℝ))
  lin : ∀ a, Spectrum (analysis (D.part a) z) (m:ℝ)

def coordinates (D : Split μ A) (y : W → Vec I) (z : W → Vec J)
    (hm : 0 < m) (hd : 0 < δ) : Coordinates D y z m δ :=
  ⟨by exact_mod_cast hm,hd,fun _ => Classical.choice (spectrum _ (Real.sqrt_nonneg _)),
    fun _ => Classical.choice (spectrum _ (Nat.cast_nonneg _))⟩

namespace Coordinates
variable (U : Coordinates D y z m δ)

def u (a : A) (w : W) := whitening (U.quad a) δ * y w
def v (a : A) (w : W) := whitening (U.lin a) δ * z w
def p (a : A) := retained (U.quad a) δ
def q (a : A) := retained (U.lin a) δ

def input (a : A) (w : W) := feature (m:ℝ) (U.p a) (U.u a w) (U.v a w)

def factors (a : A) : Spectrum (analysis (D.part a) (U.input a)) 1 :=
  Classical.choice (spectrum _ zero_le_one)

def proj := D.projection U.factors

theorem isProj : IsProj U.proj := D.projection_isProj _

end Coordinates

end Subthree.Frob.Residual.Retain
