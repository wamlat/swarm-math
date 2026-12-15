import Subthree.RunMeasuredFirst

/-! The support identities remove the projections and the normalizations from the reference measurements. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable [DecidableEq I] [DecidableEq J] {P : Matrix I I ℝ}
  {T : V → Matrix I I ℝ} {x : V → Vec J} {z : V → Vec (I × I)}
  {d p q : ℕ}
open Ent.Normal (pairVec pair_inner)
open Quad (vectorize flatten lifted)
open FactorTerm

omit [DecidableEq I] in
lemma scale_linear (hp : IsProj P) (hn : 0 < n)
    {u : Vec I} (hu : P * u = u) (x : Vec I) :
    √n * ⟪((√n)⁻¹ • P)*x,u⟫ = ⟪x,u⟫ := by
  rw [Matrix.smul_mul,real_inner_smul_left,move_left,hp.symm,hu,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hn).ne']

omit [DecidableEq I] in
lemma scale_quadratic (hp : IsProj P) (hn : 0 < n)
    {M : Matrix I I ℝ} (hs : Mᵀ = M) (h : P * M = M) (x : Vec I) :
    n * ⟪((√n)⁻¹ • P)*x, M * (((√n)⁻¹ • P)*x)⟫ = ⟪x,M*x⟫ := by
  have ht : M * P = M := by
    simpa only [Matrix.transpose_mul,hp.symm,hs] using congrArg Matrix.transpose h
  rw [Matrix.smul_mul,Matrix.mul_smul,real_inner_smul_left,real_inner_smul_right,
    ← Matrix.mul_assoc,ht,move_left,hp.symm,← Matrix.mul_assoc,h,
    ← mul_assoc (√n)⁻¹,← sq,inv_pow,Real.sq_sqrt hn.le,mul_inv_cancel_left₀ hn.ne']

lemma scale_power (hp : IsProj P) (hn : 0 < n)
    {M : Matrix I I ℝ} (hs : Mᵀ = M) (h : P * M = M) (x : Vec I) (d : ℕ) :
    n * ⟪((√n)⁻¹ • P)*x, M^(d+1) * (((√n)⁻¹ • P)*x)⟫ = ⟪x,M^(d+1)*x⟫ := by
  apply scale_quadratic hp hn
  · rw [Matrix.transpose_pow,hs]
  rw [pow_succ',← Matrix.mul_assoc,h]

end Subthree.Frob.Residual.Retain
