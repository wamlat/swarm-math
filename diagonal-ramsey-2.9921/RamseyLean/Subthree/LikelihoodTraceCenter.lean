import Subthree.RunWeightedMeasurement

/-! A supported quadratic coefficient contracts against the retained projection by its trace. -/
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
lemma support_pair {M : Matrix I I ℝ} {S : Vec (I × I)} (h : M = -flatten S)
    (hp : IsProj P) (hs : P * M = M) (u : Vec I) :
    ⟪vectorize P,S⟫ = -M.trace ∧ ⟪lifted u,S⟫ = -⟪u,M*u⟫ := by
  have ht : flatten S = -M := by rw [h,neg_neg]
  constructor
  · rw [← flat_inner (Equiv.refl _)]
    change ⟪P,flatten S⟫ = _
    rw [ht,inner_neg_right,inner_trace,hp.symm,hs]
  have he : S = vectorize (flatten S) := rfl
  rw [real_inner_comm,he,Quad.lifted_form,ht,Matrix.neg_mul,inner_neg_right]

omit [DecidableEq I] [DecidableEq J] in
lemma first_identity {M : Matrix I I ℝ} {S : Vec (I × I)} (h : M = -flatten S)
    (hp : IsProj P) (hs : P * M = M) (u : Vec I) (v b : Vec J) (n : ℝ) :
    ⟪feature n P u v,packCoeff b S⟫ =
      √n * ⟪v,b⟫ - (√n * ⟪u,M*u⟫ - M.trace)/2 := by
  obtain ⟨ht,hq⟩ := support_pair h hp hs u
  rw [feature,packCoeff,pair_inner,pair_inner,inner_zero_right,zero_add,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc (1/√2) (1/√2),← sq,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    inner_sub_left,real_inner_smul_left,ht,hq]
  ring

end Subthree.Frob.Residual.Retain
