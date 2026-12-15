import Subthree.LossComparison

/-! Bound a pairing against arbitrary separate factors by testing signed sublists of the two matched lists. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

def FactorBound (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ) (d : ℝ) :=
  ∀ u v : W → I → ℝ, (∀ i l, |u i l| ≤ f i l) → (∀ i l, |v i l| ≤ g i l) →
    |onHits μ u v K| ≤ d

def perLabel (μ : Weights W) (u v : W → I → ℝ) (K : I → W → W → ℝ) (l : I) :=
  (Wick.squared μ).mean (fun w => u w.1 l * v w.2 l * K l w.1 w.2)

lemma FactorBound.by_label (h : FactorBound μ f g K d)
    (hu : ∀ i l, |u i l| ≤ f i l) (hv : ∀ i l, |v i l| ≤ g i l) :
    ∑ l, |perLabel μ u v K l| ≤ d := by
  let s := fun l => if 0 ≤ perLabel μ u v K l then (1:ℝ) else -1
  have hs (l) : |s l| = 1 := by unfold s; split <;> simp
  have hm (l) : s l * perLabel μ u v K l = |perLabel μ u v K l| := by
    unfold s
    split
    next ha => rw [one_mul,abs_of_nonneg ha]
    next ha => rw [neg_one_mul,abs_of_neg (lt_of_not_ge ha)]
  have ht := h (fun i l => s l * u i l) v
    (fun i l => by rw [abs_mul,hs,one_mul]; exact hu i l) hv
  apply le_trans _ ((le_abs_self _).trans ht)
  rw [onHits_fin]
  apply le_of_eq
  refine sum_congr rfl fun l _ => ?_
  rw [← hm,perLabel,← Weights.mean_scale]
  simp only [mul_assoc]

end Subthree.Labels
