import Subthree.CoarseTwice

/-! The kernel of column responses is the twofold scalar action on the Gram kernel. -/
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

omit [Fintype V] in
lemma response_twice (μ : Weights W) (x : W → Vec K) (B : W → V → ℝ) :
    Tensor.kernel (response μ x B) = Sections.twice μ (Weighted.flip B) (Tensor.kernel x) := by
  funext i j
  rw [Tensor.kernel,real_inner_comm,response,response,moment_test]
  apply congrArg μ.mean
  funext w
  rw [real_inner_comm,moment_test]
  rfl

lemma response_bound (ht : Weighted.Tests ν μ (Weighted.flip B) a H)
    (ho : Weighted.Op μ ν B b) (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p) (he : Even p)
    (hx : gramMoment μ x (order (order p)) ≤ D) :
    gramMoment ν (response μ x B) p ≤ doubleCost a b H p D := by
  rw [gramMoment,response_twice]
  exact twice_bound ht (ho.adj hb) ha hb.le hp he _ hx

omit [Fintype K] [Fintype V] in
lemma signal_density (h : Ent.DensityLaw μ ρ f) (hf : 0 < μ.mean f)
    (x : W → Vec K) (B : W → V → ℝ) (n r : ℝ) (v : V) :
    signal ρ x (fun w a => B w a / r) n v =
      (√n / r / μ.mean f) • response μ (fun w => f w • x w) B v := by
  ext k
  rw [signal_entry,Matrix.smul_apply,smul_eq_mul,response_entry]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm (B _ _) (f _),h.test,
    div_eq_mul_inv,mul_right_comm (B _ _) r⁻¹,Weights.mean_right]
  field_simp

end Subthree.Frob.Residual.Retain
