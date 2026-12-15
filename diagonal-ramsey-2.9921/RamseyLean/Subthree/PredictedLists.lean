import Subthree.LabelObservation

/-! Conditional lists obey the original fractional bounds. The mean
squared length costs only a logarithm of the partition size. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

open Labels
variable {u : W → L → ℝ} {n k : ℕ} {C τ : ℝ} {r : W → W}

omit [DecidableEq W] in
lemma mean_power (μ : Weights W) (hf : ∀ i, 0 ≤ f i) (d : ℕ) :
    μ.mean f ^ d ≤ μ.mean (fun i => f i ^ d) :=
  (convexOn_pow d).map_sum_le (p := f) (fun i _ => μ.nonneg i) μ.total (fun i _ => hf i)

omit [DecidableEq W] in
lemma exp_mean (μ : Weights W) (f : W → ℝ) :
    exp (μ.mean f) ≤ μ.mean (fun i => exp (f i)) :=
  convexOn_exp.map_sum_le (p := f) (fun i _ => μ.nonneg i) μ.total (fun _ _ => Set.mem_univ _)

omit [Fintype L] in
lemma parts (μ : Weights W) (z : W → W) (u : W → L → ℝ) (T : Finset L) (i : W) :
    partialSum (estimates μ z u) T i = project μ z (partialSum u T) i := by
  exact (mean_fin (law μ z i) T u).symm

theorem predicted_family (h : Family μ u n k C) (z : W → W) :
    Family μ (estimates μ z u) n k C := by
  refine ⟨h.power,h.width,h.constant,h.size,?_,?_,?_,?_,?_⟩
  · exact fun i l => (law μ z i).mean_nonneg fun j => h.nonneg j l
  · exact fun i l => (law μ z i).mean_le fun j => h.one j l
  · intro l
    exact (preserve μ z (fun j => u j l)).trans_le (h.rare l)
  · intro i
    rw [show (∑ l, estimates μ z u i l) = _ from parts μ z u univ i]
    exact (law μ z i).mean_le h.length
  intro S hs p hp
  simp_rw [parts]
  apply (μ.mean_mono (fun i => mean_power (law μ z i) (ps_nn h.nonneg S) p)).trans
  exact (preserve μ z (fun i => (partialSum u S i)^p)).trans_le (h.tails S hs p hp)

lemma cost_inside (z : W → W) {i : W} (hi : 0 < μ.mass i) (hf : ∀ j, 0 ≤ f j) :
    weight μ z i * (law μ z i).mean f ≤ μ.mean f := by
  have hp := weight_positive hi z
  rw [Weights.mean,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases he : z j = z i
  · rw [law_mass μ z hi he,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  have hz : (law μ z i).mass j = 0 := by simp [law,prob,part_mem,he]
  rw [hz,zero_mul,mul_zero]
  exact mul_nonneg (μ.nonneg _) (hf _)

def squareLength (v : L → ℝ) := ∑ l, (v l)^2

lemma conditional_length (μ : Weights W) (z : W → W) (u : W → L → ℝ) (i : W) :
    squareLength (estimates μ z u i) =
    (law μ z i).mean (fun j => matchesAt (estimates μ z u) u i j) := by
  simp only [squareLength,matchesAt,mean_fin,Weights.mean_scale,pow_two,estimates,project]

variable [DecidableEq L]

theorem cell_length (h : Family μ u n k C) (z : W → W) {i : W} (hi : 0 < μ.mass i) :
    speed (k*C)*squareLength (estimates μ z u i) ≤
      log (1+4*(k:ℝ)) - log (weight μ z i) := by
  have hp := weight_positive hi z
  have he := (predicted_family h z).match_exp h i
  have hx := (cost_inside z hi (f := fun j =>
      exp (speed (k*C)*matchesAt (estimates μ z u) u i j)) (fun _ => (exp_pos _).le)).trans he
  rw [conditional_length,← Weights.mean_scale]
  rw [← Real.log_div (by positivity) hp.ne',Real.le_log_iff_exp_le (by positivity)]
  exact (exp_mean _ _).trans ((le_div_iff₀' hp).mpr hx)

theorem length_cost (h : Family μ u n k C) (z : W → W) :
    μ.mean (fun i => squareLength (estimates μ z u i)) ≤
      (log (1+4*(k:ℝ)) + size z) / speed (k*C) := by
  have hm := h.width
  have hc := h.constant
  rw [le_div_iff₀' (speed_pos (by positivity : 0 < k*C)),← Weights.mean_scale]
  apply (μ.mean_except (fun _ hi => cell_length h z hi)).trans
  simp only [sub_eq_add_neg,Weights.mean_add,Weights.mean_const]
  exact add_le_add_right (information μ z) _

end Observe
end Subthree
