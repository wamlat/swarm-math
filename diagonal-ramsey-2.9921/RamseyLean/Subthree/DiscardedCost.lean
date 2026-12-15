import Subthree.DiscardedFourth

/-! A discarded block saves a full inverse scale in the expected squared contraction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

def lossPrice (a b c : ℝ) (G H : ℕ → ℝ) :=
  c*b*(a + G 8 + H 4 + 1)

lemma scaled_second (hl : 0 < L₀) (hx : L₀^2 * gramMoment μ x 2 ≤ a) :
    gramMoment μ x 2 ≤ ((a+1)/L₀)^2 := by
  rw [div_pow,le_div_iff₀' (sq_pos_of_pos hl)]
  exact hx.trans (by nlinarith only [sq_nonneg (a+1/2)])

lemma discarded_cost {v : W → Vec J}
    (hl : 0 < L₀) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : Op Z c) (hz : ‖Z‖ ≤ b*N) (e : I × J ≃ K)
    (hx : Envelope μ x G) (hv : Envelope μ v H) (hs : L₀^6*gramMoment μ x 2 ≤ a) :
    energy μ (fun i => Z*Tensor.box e (x i) (v i)) ≤ lossPrice a b c G H * N/L₀ := by
  have h₄ := discarded_fourth hs (hx 8)
  have hn := add_nonneg (add_nonneg ha (hx.nonneg 8)) (hv.nonneg 4)
  have h₂ := scaled_second hl (discarded_box h₄ (hv 4) e)
  exact (Localize.image_energy h hc hz (by positivity) h₂).trans_eq
    (by unfold lossPrice; ring)

end Slots

end Subthree.Frob
