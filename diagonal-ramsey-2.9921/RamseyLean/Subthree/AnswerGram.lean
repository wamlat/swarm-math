import Subthree.NearPair

/-! The mean pairing of two responses is a mixed inner-product square tested on the row Gram matrix. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

omit [DecidableEq I] [Fintype V] in
lemma answer_cross (μ : Weights W) (L : W → V → ℝ) (x z : W → Vec I) (y : V) :
    ⟪answer μ L x y,answer μ L z y⟫ =
      μ.mean (fun i => μ.mean fun j => L i y * L j y * ⟪x i,z j⟫^2) := by
  rw [answer,answer,inner_neg_left,inner_neg_right,neg_neg,Quad.cov,sum_inner]
  simp only [Quad.cov,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Quad.dyad_inner,Weights.mean,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq I] in
lemma gram_pair (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (x z : W → Vec I) (r : ℝ) :
    μ.avg (fun i j => Weighted.gram ν L r i j * ⟪x i,z j⟫^2) =
      r⁻¹ * ν.mean (fun y => ⟪answer μ L x y,answer μ L z y⟫) := by
  simp only [Weights.avg_rows,answer_cross]
  rw [ν.mean_comm μ (fun y i => μ.mean (fun j => L i y * L j y * ⟪x i,z j⟫^2)),
    ← Weights.mean_scale]
  apply congrArg μ.mean
  funext i
  rw [ν.mean_comm μ (fun y j => L i y * L j y * ⟪x i,z j⟫^2)]
  simp only [Weights.mean_right,Weighted.gram,Weighted.comp,Weighted.flip,
    mul_assoc r⁻¹,Weights.mean_scale]

variable {r : ℝ} {z : W → Vec I}

theorem Near.gram (h : Near μ L ν x c (t^2)) (g : Near μ L ν z c (t^2))
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hn : 0 < n) (hr : n ≤ r) :
    -(t^2 + 2*c*t) ≤ n * μ.avg (fun i j => Weighted.gram ν L r i j * ⟪x i,z j⟫^2) := by
  have h₁ := hn.trans_le hr
  rw [gram_pair,← mul_assoc,← div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pair g hc ht) (div_nonneg hn.le h₁.le))
  exact le_mul_of_le_one_left (neg_nonpos.mpr (by positivity)) ((div_le_one h₁).mpr hr)

end Normal
end Subthree.Ent
