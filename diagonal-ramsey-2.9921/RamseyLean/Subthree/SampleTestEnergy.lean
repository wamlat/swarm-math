import Subthree.SampleSchwarz

/-! After many draws only the squared bias in each column law contributes to the prediction bound. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def bias (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :=
  μ.mean fun x => (ν.mean (T x))^2

def combined (μ : Weights W) (n : ℕ) (c : L → Column ν) (T : W → V → ℝ) :=
  bias μ ν T + blend n (fun l => bias μ (c l).law T)

lemma estimate_cost (μ : Weights W) (ν : Weights V) (hT : ∀ x y, |T x y| ≤ B)
    (ht : 0 < t) :
    (draws t ν).mean (fun Y => μ.mean fun x => estimate (T x) Y ^ 2) ≤
      B^2/t + bias μ ν T := by
  rw [Weights.mean_comm _ μ (fun Y x => estimate (T x) Y ^ 2)]
  apply (μ.mean_mono fun x => estimate_square ν (hT x) ht).trans
  rw [Weights.mean_add,Weights.mean_const]
  exact le_rfl

lemma testing_bound (hf : Family μ u n k C) (c : L → Column ν)
    (hT : ∀ x y, |T x y| ≤ B) (ht : 0 < t) :
    testing μ n t c T ≤ (1+k) * (B^2/t) + combined μ n c T := by
  rw [testing,mixture]
  apply (add_le_add (estimate_cost μ ν hT ht)
    (blend_le n fun l => estimate_cost μ (c l).law hT ht)).trans
  rw [blend_add _ (fun _ => B^2/t) (fun l => bias μ (c l).law T)]
  have hl := blend_const hf (by positivity : 0 ≤ B^2/t)
  unfold combined
  linarith only [hl]

end Subthree.Labels.Samples
