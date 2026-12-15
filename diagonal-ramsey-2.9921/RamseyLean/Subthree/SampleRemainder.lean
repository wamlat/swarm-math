import Subthree.SampleBox

/-! Separate the discarded likelihood from the truncated term using the same empirical mean. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def missing (μ : Weights W) (u : W → L → ℝ) (n t : ℕ) (c : L → Column ν)
    (T : W → V → ℝ) :=
  (draws t ν).mean fun Y => μ.mean fun x =>
    ((∑ l, (c l).loss n Y * u x l) / n) * estimate (T x) Y

def averaged (μ : Weights W) (u : W → L → ℝ) (n : ℕ) (c : L → Column ν)
    (T : W → V → ℝ) :=
  μ.mean fun x => (∑ l, u x l * (c l).law.mean (T x)) / n

lemma remainder_eq (μ : Weights W) (u : W → L → ℝ) (hn : 0 < n)
    (c : L → Column ν) (T : W → V → ℝ) (ht : 0 < t) :
    truncated μ u n t c T + missing μ u n t c T = averaged μ u n c T := by
  unfold truncated missing averaged
  rw [← Weights.mean_add]
  have he (Y : Fin t → V) (x : W) :
      density n c Y * (posterior u n c Y x * estimate (T x) Y) +
        ((∑ l, (c l).loss n Y * u x l) / n) * estimate (T x) Y =
      ((∑ l, (c l).ratio Y * u x l) / n) * estimate (T x) Y := by
    rw [← mul_assoc,posterior_eq hn,← add_mul,← add_div,← sum_add_distrib]
    simp only [← add_mul,Column.loss,add_sub_cancel]
  simp_rw [← Weights.mean_scale,← Weights.mean_add,he]
  rw [Weights.mean_comm _ μ (fun Y x => ((∑ l, (c l).ratio Y * u x l) / n) * estimate (T x) Y)]
  apply congrArg μ.mean
  funext x
  simp only [div_mul_eq_mul_div,sum_mul]
  simp only [div_eq_mul_inv,Weights.mean_right,mean_fin]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_comm ((c l).ratio _) (u x l),mul_assoc,Weights.mean_scale,
    Column.iid,estimate_mean _ _ ht]

end Subthree.Labels.Samples
