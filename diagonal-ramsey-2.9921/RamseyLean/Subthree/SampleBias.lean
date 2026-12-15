import Subthree.SampleTestEnergy

/-! Separate the constant term in the filled densities from the original column tests. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def pairing (μ : Weights W) (ν : Weights V) (v : V → L → ℝ) (T : W → V → ℝ) (l : L) :=
  μ.mean fun x => (ν.mean fun y => v y l * T x y)^2

lemma filled_mean (hv : Family ν v n m D) (l : L) (f : V → ℝ) :
    (columns hv l).law.mean f =
      shift ν v n D l * ν.mean f + n/D * ν.mean (fun y => v y l * f y) := by
  rw [Column.integrate]
  simp only [columns,add_mul,mul_assoc,Weights.mean_add,Weights.mean_scale]

lemma filled_bias (μ : Weights W) (hv : Family ν v n m D)
    (T : W → V → ℝ) (l : L) :
    bias μ (columns hv l).law T ≤
      2 * bias μ ν T + (2*(n/D)^2) * pairing μ ν v T l := by
  rw [bias,bias,pairing,← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro x
  rw [filled_mean]
  have hs := pow_le_pow_left₀ (shift_range hv l).1 (shift_range hv l).2 2
  rw [one_pow] at hs
  have hm := mul_le_of_le_one_left (sq_nonneg (ν.mean (T x))) hs
  nlinarith only [hm,sq_nonneg (shift ν v n D l * ν.mean (T x) -
    n/D * ν.mean (fun y => v y l * T x y))]

lemma combined_bound (μ : Weights W) (hv : Family ν v n m D) (T : W → V → ℝ) :
    combined μ n (columns hv) T ≤ (1 + 2*m) * bias μ ν T +
      (2/D^2) * ∑ l, pairing μ ν v T l := by
  have hn := hv.power
  have hd := hv.constant
  unfold combined
  apply (add_le_add_right (blend_le n (filled_bias μ hv T)) _).trans
  rw [blend_add n (fun _ => 2 * bias μ ν T) (fun l => 2*(n/D)^2 * pairing μ ν v T l)]
  have hp : 0 ≤ bias μ ν T := μ.mean_nonneg fun _ => sq_nonneg _
  apply (add_le_add_right (add_le_add_left (blend_const hv
    (by positivity : 0 ≤ 2 * bias μ ν T)) _) _).trans
  unfold blend
  rw [← mul_sum]
  apply le_of_eq
  field_simp
  ring

end Subthree.Labels.Samples
