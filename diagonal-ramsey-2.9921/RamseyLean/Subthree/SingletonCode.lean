import Subthree.BlockCode

/-! Retained coordinates suffice to reconstruct the differences on a singleton. -/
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

lemma singleton_code (hq : Coordinates Q) (hd : Q.trace ≤ a*N^2*L₀^6)
    (hp : IsProj P) (hx : energy μ x ≤ a*N) :
    Code μ (refined μ Q P x) 1 N L₀ a := by
  obtain ⟨K,hK,F,hf,he,hc⟩ := hq
  refine ⟨K,hK,fun i => F*deviation μ x i,(1-P)*Fᵀ,
    (deviation_centered μ x).map F,?_,hc.trans_le hd,
    Op.weaken (Op.trans hp.compl.bound zero_le_one (Op.transpose hf zero_le_one))
      (by norm_num),?_⟩
  · exact (contracted_energy hf μ _).trans ((deviation_energy μ x).trans hx)
  · intro i j
    rw [refined,trim_delta,projectRows,projectRows,← Matrix.mul_sub,
      ← Matrix.mul_sub,deviation,deviation,sub_sub_sub_cancel_right,
      Matrix.mul_assoc (1-P) Fᵀ,← Matrix.mul_assoc Fᵀ,he]

end Slots

end Subthree.Frob
