import Subthree.LossEnergy

/-! The energy increases with the deleted sets and is bounded by four pairings with the full squared overlap. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

lemma loss_energy_mono (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r : ℝ)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (ha : ∀ l, a l ⊆ b l) :
    lossEnergy μ ν L r f g a ≤ lossEnergy μ ν L r f g b :=
  sub_nonneg.mp ((onHits_nonneg μ hf hg (fun _ _ _ => sq_nonneg _)).trans
    (loss_increment μ ν L r hf hg ha))

lemma loss_total (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r : ℝ)
    (f g : W → I → ℝ) :
    lossEnergy μ ν L r f g (fun _ => univ) =
      onHits μ f f (fun _ i j => Weighted.gram ν L r i j ^ 2) +
      onHits μ f g (fun _ i j => Weighted.gram ν L r i j ^ 2) +
      (onHits μ g f (fun _ i j => Weighted.gram ν L r i j ^ 2) +
        onHits μ g g (fun _ i j => Weighted.gram ν L r i j ^ 2)) := by
  simp only [lossEnergy,onHits,removed,loss_full,Pi.add_apply,add_mul,mul_add,
    sum_add_distrib,Weights.mean_add]
  ac_rfl

end Subthree.Labels
