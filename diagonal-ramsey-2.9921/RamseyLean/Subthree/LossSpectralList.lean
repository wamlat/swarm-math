import Subthree.LossCollisionMean

/-! After spectral truncation, the threshold indicators on the columns satisfy the full family bounds. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
open scoped Matrix.Norms.Frobenius
variable {t : ℝ} {X : Matrix W I ℝ}

lemma spectral_list (ht : TransferTest μ ν L b B)
    (h : Signs.Bounds ν μ (Weighted.flip L) n b d) (hg : Family μ g n m D)
    (hd : 0 < δ) (hp : 0 < t) (hx : Frob.Op X (t/√(n:ℝ))) :
    Family ν (highList δ (response μ L X)) n (responseWidth m t (surcharge δ) d)
      (responseConstant B t (surcharge δ) d) :=
  response_family h ht.transpose.op ht.bound.le hg.power hg.width hg.size hp hx
    (by unfold surcharge; positivity) (fun _ _ => highBit_nn _ _)
    (fun _ _ => highBit_le _ _) (fun _ _ => highBit_cost hd _)

lemma spectral_error (ht : TransferTest μ ν L b B)
    (he : (n:ℝ)⁻¹ * ‖X - rows μ g‖^2 ≤ η) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, (signal μ L g y l - response μ L X y l)^2) ≤ B*η := by
  have hy := response_distance ht.op ht.bound g X
  have hz := energy_diff ν (signal μ L g) (response μ L X) 1
  simp only [one_smul,one_mul] at hz
  rw [← hz]
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left he ht.bound.le))

end Subthree.Labels
