import Subthree.CoarseMaskPower

/-! The scaled pair moment of a column signal is bounded in terms of a raw moment and a lower bound for the cell mass. -/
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
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)
variable {ρ σ : Weights W} {B : W → V → ℝ}
open Pivot (column column_analysis)
open Sections (twice order order_even twice_bound doubleCost)
variable {p : ℕ} {D H a : ℝ} {f : W → ℝ}

def signalCost (p : ℕ) (a b H D ε : ℝ) :=
  ((1/ε)^2)^(4*p) * doubleCost a b H (4*p) D

theorem signal_bound (ht : Weighted.Tests ν μ (Weighted.flip B) a H)
    (ho : Weighted.Op μ ν B b) (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p)
    (h : Ent.DensityLaw μ ρ f) (hf : ∀ w, |f w| ≤ 1) (he : 0 < ε) (hm : ε ≤ μ.mean f)
    (hn : 0 < n) (hr : n ≤ r) (hx : gramMoment μ x (order (order (4*p))) ≤ D) :
    pairMoment ν n (signal ρ x (fun w v => B w v / r) n) p ≤ signalCost p a b H D ε := by
  have hf' := he.trans_le hm
  rw [signal_pair h hf' _ _ _ hn]
  have hu : n/r/μ.mean f ≤ 1/ε :=
    (div_le_div_of_nonneg_right ((div_le_one (hn.trans_le hr)).mpr hr) hf'.le).trans
      (one_div_le_one_div_of_le he hm)
  have hv : 0 ≤ n/r/μ.mean f :=
    div_nonneg (div_nonneg hn.le (hn.trans_le hr).le) hf'.le
  have hg := (mask_power μ x (order_even _) hf).trans hx
  apply mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hv hu 2) _)
    (response_bound ht ho ha hb (by omega : 1 ≤ 4*p) ((by decide : Even 4).mul_right p)
      hg) (Slots.gram_nonneg _ _ _) (by positivity)

end Subthree.Frob.Residual.Retain
