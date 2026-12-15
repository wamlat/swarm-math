import Subthree.SharpLimit

/-! The transfer estimate is available for each retained graph matrix,
in both directions and at the same constants. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

structure TransferTest (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (b B : ℝ) : Prop where
  product : ProductBound μ ν L b
  zero : μ.mean (fun i => ν.mean (L i)) = 0
  op : Op μ ν L B
  bound : 0 < B

lemma transfer_input {s t u η c : ℝ} (h : Input μ ν L s t u η c) :
    TransferTest μ ν L ((2+Ent.C u η)/(c/2)) (cost u η c) := by
  refine ⟨from_input h,?_,h.op,h.budget⟩
  simp only [h.tests.centred,Weights.mean_const]

namespace TransferTest
variable (h : TransferTest μ ν L b B)
include h

lemma transpose : TransferTest ν μ (Weighted.flip L) b B :=
  ⟨h.product.flip,center_flip h.zero,h.op.adj h.bound,h.bound⟩

theorem sharp (hf : Family μ f n k C) (hr : Family μ r n m D)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, signal μ L f y l *
      (if signal μ L r y l ≤ δ then signal μ L r y l else 0)) ≤
        sharpCost n k m b B C D δ :=
  signal_sharp h.product h.zero h.transpose.op h.bound.le hf hr hδ hd

theorem small (hf : Family μ f n k C) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, if signal μ L f y l ≤ δ
      then signal μ L f y l ^ 2 else 0) ≤ sharpCost n k k b B C C δ := by
  simpa only [mul_ite,mul_zero,sq] using h.sharp hf hf hδ hd

end TransferTest
end Subthree.Labels
