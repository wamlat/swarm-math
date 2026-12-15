import Subthree.RadialIndependence
import Subthree.FrameBlocks

/-! Squared coordinates and their proportions. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale
open _root_.Subthree.Regular.Frame
variable {ι : Type} [Fintype ι]


def energyAt (i : ι) (x : ι → ℝ) := (x i)^2/2
def ratio (i : ι) (x : ι → ℝ) := energyAt i x / energy x
def direction (x : ι → ℝ) (i : ι) := ratio i x

omit [Fintype ι] in
lemma at_meas (i : ι) : Measurable (energyAt i) := by unfold energyAt; fun_prop

lemma ratio_meas (i : ι) : Measurable (ratio i) := (at_meas i).div energy_meas
lemma direction_meas : Measurable (direction (ι := ι)) := Measurable.of_eval ratio_meas

lemma sum_at (x : ι → ℝ) : ∑ i, energyAt i x = energy x := by
  simp only [energyAt,energy,Finset.sum_div]

lemma at_pos : ∀ᵐ x ∂stdLaw ι, ∀ i, 0 < energyAt i x := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂stdLaw ι, x i ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact Measure.pi_hyperplane (fun _ => gaussianReal 0 1) i 0
  exact h.mono fun x hx => half_pos (sq_pos_of_ne_zero hx)

lemma energy_bound (i : ι) (x : ι → ℝ) : energyAt i x ≤ energy x := by
  rw [← sum_at]
  exact Finset.single_le_sum (f := fun j => energyAt j x) (fun j _ => by unfold energyAt; positivity) (Finset.mem_univ i)

lemma ratio_bound (i : ι) (x : ι → ℝ) : ratio i x ∈ Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ energyAt i x := by unfold energyAt; positivity
  refine ⟨div_nonneg h₀ (nonneg x),?_⟩
  rcases (nonneg x).eq_or_lt with he|he
  · simp [ratio,← he]
  exact (div_le_one he).mpr (energy_bound i x)

lemma ratio_scale (i : ι) {b : ℝ} (hb : 0 < b) (x : ι → ℝ) :
    ratio i (diagonal (fun _ => b) x) = ratio i x := by
  have he : energy (diagonal (fun _ => b) x) = b^2 * energy x := by
    simp only [energy,diagonal,mul_pow,← Finset.mul_sum,mul_div_assoc]
  have hi : energyAt i (diagonal (fun _ => b) x) = b^2 * energyAt i x := by
    simp only [energyAt,diagonal,mul_pow,mul_div_assoc]
  rw [ratio,hi,he,mul_div_mul_left _ _ (by positivity : b^2 ≠ 0)]
  rfl

theorem free : IndepFun (direction (ι := ι)) energy (stdLaw ι) :=
  independent direction_meas (fun _ hb x => funext fun i => ratio_scale i hb x)

lemma free_coord (i : ι) : IndepFun (ratio i) energy (stdLaw ι) :=
  independent (ratio_meas i) (fun _ hb x => ratio_scale i hb x)

theorem energy_law (h : 0 < Fintype.card ι) :
    (stdLaw ι).map energy = gammaMeasure ((Fintype.card ι:ℝ)/2) 1 := by
  let G := standardFrame (Fintype.card ι)
  let e := Fintype.equivFin ι
  have he : energy ∘ G.block e = G.radius Finset.univ := by
    ext x
    exact congrArg (· / (2:ℝ)) (Equiv.sum_comp e (fun i => (G.W i x)^2))
  rw [← G.block_law e.injective,Measure.map_map energy_meas (G.block_measurable _),he,
    G.radius_law _ (by simpa using h),Finset.card_univ,Fintype.card_fin]

lemma at_law (i : ι) : (stdLaw ι).map (energyAt i) = gammaMeasure (1/2) 1 := by
  have he : (stdLaw ι).map (Function.eval i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i).map_eq
  let G := standardFrame 1
  have h := G.radius_law {0} (by simp)
  have hr : (fun x : ℝ => x^2/2) ∘ G.W 0 = G.radius {0} := by
    ext; simp [Frame.radius]
  rw [show energyAt i = (fun x : ℝ => x^2/2) ∘ Function.eval i from rfl,
    ← Measure.map_map (by fun_prop) (show Measurable (Function.eval i : (ι → ℝ) → ℝ) from measurable_pi_apply _),he,← G.standard 0,
    Measure.map_map (by fun_prop) (G.measW _),hr,h]
  simp

end Rescale
end Subthree.Regular
