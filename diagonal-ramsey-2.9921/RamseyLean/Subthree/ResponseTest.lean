import Subthree.TrialLimit

/-! The asymptotic response test at fixed norm and positivity bounds, uniformly in all finite spaces and choices of indicators. -/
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

def Pass (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (x : W → Vec I)
    (c K ε δ : ℝ) :=
  ∀ S : V → Shape I, (∀ y, (S y).Safe K ε) → ∀ k : V → ℝ, (∀ y, k y = 0 ∨ k y = 1) →
    Quad.statistic μ ν L x (fun y => (S y).mat) k - c * ν.mean k ≤ δ

theorem response_test (b p D H B : ℝ) (ha : 1 ≤ A) (hk : 0 ≤ K)
    (he : 0 < ε) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
        {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {x : W → Vec I},
        Data μ ν L n b p D H → Quad.Fit μ x n A B → Pass μ ν L x (b*A^2) K ε δ := by
  let t := (|fixedCost b p K ε| + 1) / δ
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [(error_limit b K ε t A B D H).eventually (ge_mem_nhds zero_lt_one)]
    with n hn I W V _ _ _ _ μ ν L x h hx
  intro S hs k hc
  apply le_of_mul_le_mul_left _ ht
  rw [show t*δ = |fixedCost b p K ε|+1 from div_mul_cancel₀ _ hd.ne']
  exact (trial h.nn h.op h.test hx ha hk hs ht.le he hc).trans
    (add_le_add (le_abs_self _) ((h.error hx (zero_le_one.trans ha) K ε t).trans hn))

end Normal
end Subthree.Ent
