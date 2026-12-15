import Subthree.BandWeights

/-! One positive rate for the normalized test at each fixed amplitude, valid for every admissible band. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights I} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → I → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}

def testRate (τ u η c : ℝ) :=
  min (Ent.rate u η c/(4*τ^2)) ((projRate u η c/τ^4)/2)

theorem graph_tails (h : D.Cut n t F) (ht : Weighted.cost u η c*(2/c)^2 ≤ t)
    (hg : Weighted.Input μ ν T n r u η c) (hx : x = raw ν T r)
    (hτ : 1 ≤ τ) (hr : ∀ i j, |R i j| ≤ τ) :
    D.Tails n τ F ν (response μ x T) (Weighted.comp μ R T) (testRate τ u η c) (2*exp 1) := by
  have hp : Projected μ x n (projRate u η c) := hx.symm ▸ full_projections hg
  have hv : ∀ y, ‖response μ x T y‖^2 ≤ (Weighted.cost u η c*(2/c)^2)*n := by
    rw [hx]
    exact (response_prior hg).size
  have ha := hg.tests.positive
  have hb := hp.positive
  have hτ' := zero_lt_one.trans_le hτ
  have hc : 0 < testRate τ u η c := by unfold testRate; positivity
  have hs : 2*testRate τ u η c ≤ projRate u η c/τ^4 := by
    unfold testRate
    linarith only [min_le_right (Ent.rate u η c/(4*τ^2)) ((projRate u η c/τ^4)/2)]
  have hl : 4*testRate τ u η c*τ^2 ≤ Ent.rate u η c := by
    rw [mul_comm (4:ℝ),mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 4*τ^2)).mp (min_le_left _ _)
  apply D.tails h hp ht hτ hv hc hs
  exact replacement_tail (fun _ hg' => hg.tests.col_exp hg') hτ' hl hr


end Band

end Residual

end Subthree.Frob
