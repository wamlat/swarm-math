import Subthree.HeavyMinimal

/-! Represent squared frequencies as averages over two independent rows. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def shared (u : W → L → ℝ) (S : Finset (Fin d → L)) (x y : W) :=
  ∑ b ∈ S, monomial u b x * monomial u b y

omit [Fintype L] in
lemma mass_avg (μ : Weights W) (u : W → L → ℝ) (S : Finset (Fin d → L)) :
    massOf μ u S = μ.avg (shared u S) := by
  unfold massOf frequency
  rw [Weights.avg_rows]
  unfold shared
  simp only [mean_fin,mean_square]

omit [Fintype W] in
lemma shared_full (u : W → L → ℝ) (d : ℕ) (x y : W) :
    shared u (univ : Finset (Fin d → L)) x y = matchesAt u u x y ^ d := by
  unfold shared monomial
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => L)
    (fun _ l => u x l * u y l),prod_const,card_univ,Fintype.card_fin]
  rfl

lemma Family.shared_range (hf : Family μ u n k C) (S : Finset (Fin d → L)) (x y : W) :
    0 ≤ shared u S x y ∧ shared u S x y ≤ matchesAt u u x y ^ d := by
  have hp (b : Fin d → L) := mul_nonneg (hf.product_range b x).1 (hf.product_range b y).1
  rw [← shared_full]
  exact ⟨sum_nonneg (fun _ _ => hp _),
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hp _⟩

lemma Family.moments (hf : Family μ u n k C) (d : ℕ) :
    massOf μ u (univ : Finset (Fin d → L)) ≤ momentBound (speed (k*C)) (1+4*(k:ℝ)) d := by
  rw [mass_avg,Weights.avg_rows]
  apply Weights.mean_le
  intro x
  rw [show shared u (univ : Finset (Fin d → L)) x = _ from funext (shared_full u d x)]
  exact hf.match_moment hf x d

end Subthree.Labels
