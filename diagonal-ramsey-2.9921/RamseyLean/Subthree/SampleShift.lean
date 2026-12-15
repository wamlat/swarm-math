import Subthree.SampleLength

/-! Undoing the constant density corrections recovers the original match kernel, up to one separate row term. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def dot (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (T : W → V → ℝ) :=
  μ.mean fun x => ν.mean fun y => matchesAt u v x y * T x y

def adjust (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (n : ℕ) (D : ℝ) (T : W → V → ℝ) :=
  μ.mean fun x => baseShift u ν v n D x * ν.mean (T x)

lemma adjust_bound (hf : Family μ u n k C) (hv : Family ν v n m D) (T : W → V → ℝ) :
    |adjust μ ν u v n D T| ≤ √((k:ℝ)^2 * √(box μ ν T)) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (Variation.cs μ (baseShift u ν v n D) (fun x => ν.mean (T x))).trans
  apply mul_le_mul _ (bias_bound μ ν T)
    (μ.mean_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  exact μ.mean_le fun x => (sq_abs _).symm.le.trans (pow_le_pow_left₀
    (abs_nonneg _) (shift_bound hf hv x) 2)

lemma dot_eq (μ : Weights W) (u : W → L → ℝ) (hv : Family ν v n m D)
    (T : W → V → ℝ) :
    dot μ ν u v T = D * (averaged μ u n (columns hv) T - adjust μ ν u v n D T) := by
  have hn := hv.power
  have hd := hv.constant
  rw [dot,averaged,adjust,← Weights.mean_sub,← Weights.mean_scale]
  apply congrArg μ.mean
  funext x
  simp only [baseShift,filled_mean,matchesAt,sum_mul,mean_fin,mul_assoc,Weights.mean_scale,
    sum_div,mul_sub,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  field_simp
  ring

end Subthree.Labels.Samples
