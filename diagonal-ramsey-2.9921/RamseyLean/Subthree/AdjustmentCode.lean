import Subthree.ScaledCoordinates

/-! A nonsingleton correction needs only the large coordinates of the centered product. -/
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

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

lemma adjustment_code (hp : Upper μ x P (N/L₀) a) (hd : Coordinates P)
    (ha : 0 ≤ a) (hn : 0 ≤ N) (hl : 1 ≤ L₀) :
    Code μ (adjustment μ P x) (√L₀)⁻¹ N L₀ a := by
  obtain ⟨K,hK,F,hf,he,hc⟩ := hd
  have h₀ := zero_lt_one.trans_le hl
  refine ⟨K,hK,fun i => (√L₀ • F)*deviation μ x i,(-(√L₀)⁻¹) • Fᵀ,
    (deviation_centered μ x).map _,?_,hc.trans_le (hp.size.trans (scaled_size ha hn hl)),
    scaled_decoder hf L₀,?_⟩
  · rw [scaled_energy h₀.le,coordinate_cost hp.proj he]
    exact (mul_le_mul_of_nonneg_left hp.cost h₀.le).trans_eq (by field_simp)
  · intro i j
    rw [adjustment_delta,← Matrix.mul_sub,← Matrix.mul_sub,scaled_decode he h₀]

end Slots

end Subthree.Frob
