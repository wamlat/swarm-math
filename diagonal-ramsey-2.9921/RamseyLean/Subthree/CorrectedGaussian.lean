import Subthree.InvoiceBound

/-! Test any independent family of column covariances with an arbitrary signed finite correction. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

theorem corrected_gaussian (hp : ProductBound μ ν L b) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (x : W → Vec I) (S : V → Shape I) (D : W → V → ℝ)
    (hw : MarginalCap μ ν w)
    (he : ∀ i j, w i j = weightAt s (h i) (k j) ((S j).form (x i) + D i j)) :
    μ.mean (fun i => ν.mean fun j => L i j * w i j) ≤
      b * (1 + (μ.mean (fun i => ν.mean (jointBill w s x S i)) +
        4*s*nuclear (encode μ ν D))) := by
  obtain ⟨u,v,hd,hu,hv⟩ := Residual.weighted_factors μ ν D
  have hf (i : W) (j : V) (hi : 0 < μ.mass i) (hj : 0 < ν.mass j) :
      w i j = weightAt s (h i) (k j) ((S j).form (x i) + ⟪u i,v j⟫) := by
    rw [hd i j hi hj,he]
  apply (joint_support hp hs hh hk x S u v hf).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (invoice_bound hw hs x S u v hu hv)) hb

end Normal
end Subthree.Ent
