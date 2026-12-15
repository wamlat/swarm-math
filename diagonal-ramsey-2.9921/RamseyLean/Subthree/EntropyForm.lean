import Subthree.EntropySpectrum

/-! Represent supporting planes by ordinary scalar quadratic tests on the original vectors. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

omit [DecidableEq I] in
lemma moment_test (μ : Weights V) (z : V → Vec I) (A : Matrix I I ℝ) :
    ⟪momentMatrix μ z,A⟫ = μ.mean (fun v => ⟪z v,A*z v⟫) := by
  simp only [momentMatrix,cov,one_smul,sum_inner,real_inner_smul_left,move_right,
    Matrix.transpose_transpose, Weights.mean]

def specPot (a k : ℝ) (z : V → Vec I) (ρ : Weights V) :=
  k⁻¹ * ⟪(moments ρ z).q.mat (fun i => phi a ((moments ρ z).d i)),(1 : Matrix I I ℝ)⟫

def specMat (a : ℝ) (z : V → Vec I) (ρ : Weights V) :=
  (moments ρ z).q.mat (fun i => dphi a ((moments ρ z).d i))

def specSlope (a k : ℝ) (z : V → Vec I) (ρ : Weights V) (v : V) :=
  k⁻¹ * ⟪z v,specMat a z ρ * z v⟫

theorem spec_gap (ha : 0 < a) (hk : 0 < k) (z : V → Vec I) (ρ σ : Weights V) :
    k⁻¹ * ‖(moments σ z).rad a - (moments ρ z).rad a‖^2 ≤
      specPot a k z σ - specPot a k z ρ -
      (σ.mean (specSlope a k z ρ) - ρ.mean (specSlope a k z ρ)) := by
  have h := entropy_gram (moments σ z).nn (moments ρ z).nn ha
    (q := (moments σ z).q) (r := (moments ρ z).q)
  rw [(moments σ z).repr,(moments ρ z).repr,inner_sub_left,inner_sub_left,
    moment_test,moment_test] at h
  unfold specPot specSlope specMat
  rw [Weights.mean_scale,Weights.mean_scale,← mul_sub,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Ent

end Subthree
