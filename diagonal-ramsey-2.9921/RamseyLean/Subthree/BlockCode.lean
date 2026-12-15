import Subthree.BlockCorrectionCost

/-! Track the budget of a linear map that reconstructs the differences of one block. -/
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

def Code (μ : Weights W) (x : W → Vec I) (r N L₀ a : ℝ) :=
  ∃ (K : Type) (_ : Fintype K) (z : W → Vec K) (E : Matrix I K ℝ),
    Centered μ z ∧ energy μ z ≤ a*N ∧ (Fintype.card K:ℝ) ≤ a*N^2*L₀^6 ∧
    Op E r ∧ ∀ i j, x i-x j = E*(z i-z j)

lemma Code.mono (h : Code μ x c N L₀ a) (hab : a ≤ b) (hn : 0 ≤ N) :
    Code μ x c N L₀ b := by
  obtain ⟨K,hK,z,E,hz,he,hd,ho,hs⟩ := h
  exact ⟨K,hK,z,E,hz,he.trans (mul_le_mul_of_nonneg_right hab hn),
    hd.trans (by gcongr),ho,hs⟩

lemma Code.congr (h : Code μ x c N L₀ a) (he : ∀ i j, u i-u j = x i-x j) :
    Code μ u c N L₀ a := by
  obtain ⟨K,hK,z,E,hz,hc,hd,ho,hs⟩ := h
  exact ⟨K,hK,z,E,hz,hc,hd,ho,fun i j => (he i j).trans (hs i j)⟩

end Slots

end Subthree.Frob
