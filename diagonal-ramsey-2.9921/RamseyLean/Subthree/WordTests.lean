import Subthree.WordMass

/-! Products summed over an admissible set of words and tested against two separate row functions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

def allowed (G : L → L → Prop) (d : ℕ) :=
  univ.filter (fits G : (Fin d → L) → Prop)

def selectCount (u : W → L → ℝ) (v : V → L → ℝ) (S : Finset (Fin d → L)) (x : W) (y : V) :=
  ∑ a ∈ S, monomial u a x * monomial v a y

def tested (μ : Weights W) (u : W → L → ℝ) (f : W → ℝ) (a : Fin d → L) :=
  μ.mean fun x => f x * monomial u a x

omit [Fintype W] [Fintype V] in
lemma select_all (u : W → L → ℝ) (v : V → L → ℝ) (d : ℕ) (x : W) (y : V) :
    selectCount u v (univ : Finset (Fin d → L)) x y = matchesAt u v x y ^ d := by
  unfold selectCount monomial
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => L)
    (fun _ l => u x l * v y l),prod_const,card_univ,Fintype.card_fin]
  rfl

omit [Fintype L] in
lemma test_formula (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (S : Finset (Fin d → L)) (f : W → ℝ) (g : V → ℝ) :
    Samples.corr μ ν (selectCount u v S) f g =
      ∑ a ∈ S, tested μ u f a * tested ν v g a := by
  simp only [Samples.corr,selectCount,mul_sum,mean_fin]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_mul_mul_comm (f _) (g _) (monomial u _ _) (monomial v _ _),Weights.mean_scale,
    Weights.mean_right,tested]

lemma Family.select_range (hf : Family μ u n k C) (hg : Family ν v n m D)
    (S : Finset (Fin d → L)) (x : W) (y : V) :
    0 ≤ selectCount u v S x y ∧ selectCount u v S x y ≤ matchesAt u v x y ^ d := by
  have hp (a : Fin d → L) := mul_nonneg (hf.product_range a x).1 (hg.product_range a y).1
  rw [← select_all]
  exact ⟨sum_nonneg (fun _ _ => hp _),
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hp _⟩

end Subthree.Labels
