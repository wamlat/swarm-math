import Subthree.LossSum

/-! Using the sum of the two lists as a common weight controls even asymmetric matches. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

def removed (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (a : I → Finset V) (l : I) :=
  masked ν L r (a l)

def lossEnergy (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r : ℝ)
    (f g : W → I → ℝ) (a : I → Finset V) :=
  onHits μ (f+g) (f+g) (fun l i j => removed ν L r a l i j ^ 2)

lemma loss_energy_nn (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r : ℝ)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (a : I → Finset V) :
    0 ≤ lossEnergy μ ν L r f g a :=
  onHits_nonneg μ (fun i l => add_nonneg (hf i l) (hg i l))
    (fun i l => add_nonneg (hf i l) (hg i l)) (fun _ _ _ => sq_nonneg _)

lemma loss_increment (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r : ℝ)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (ha : ∀ l, a l ⊆ b l) :
    onHits μ f g (fun l i j => (removed ν L r b l i j - removed ν L r a l i j)^2) ≤
      lossEnergy μ ν L r f g b - lossEnergy μ ν L r f g a := by
  rw [onHits_fin,lossEnergy,lossEnergy,onHits_fin,onHits_fin,← sum_sub_distrib]
  refine sum_le_sum fun l _ => le_trans ?_ (loss_nested μ ν L (fun i => (f+g) i l) r (ha l))
  apply Weights.mean_mono
  intro w
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (le_add_of_nonneg_right (hg _ _)) (le_add_of_nonneg_left (hf _ _))
    (hg _ _) (add_nonneg (hf _ _) (hg _ _))

end Subthree.Labels
