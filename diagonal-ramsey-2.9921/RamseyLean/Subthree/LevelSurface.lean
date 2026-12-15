import Subthree.LevelLaw

/-! From a level where the expected squares coincide to the
normalized surface moment matrix. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}

namespace Level
variable (L : Level w)

def tau := L.z / ∑ i, w i

include L in
lemma total_pos : 0 < ∑ i, w i :=
  Finset.sum_pos (fun i _ => L.pos i) ⟨⟨0,L.size⟩,Finset.mem_univ _⟩

lemma tau_pos : 0 < L.tau := div_pos L.height L.total_pos

lemma total : L.tau * ∑ i, w i = L.z := div_mul_cancel₀ _ L.total_pos.ne'

lemma at_bound (i : Fin m) : ∀ᵐ Y ∂L.law, ‖Y i‖ ≤ L.z/w i := by
  filter_upwards [L.support] with Y h
  rw [Real.norm_eq_abs,abs_of_pos (h.1 i),le_div_iff₀ (L.pos i),mul_comm,← h.2]
  exact Finset.single_le_sum (f := fun j => w j * Y j)
    (fun j _ => mul_nonneg (L.pos j).le (h.1 j).le) (Finset.mem_univ i)

lemma finite (i : Fin m) : Integrable (fun Y => Y i) L.law :=
  Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable _ (L.at_bound i)

lemma finite_mul (i j : Fin m) : Integrable (fun Y => Y i * Y j) L.law := by
  refine Integrable.of_bound (by fun_prop) (L.z/w i * (L.z/w j)) ?_
  filter_upwards [L.at_bound i,L.at_bound j] with Y hi hj
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

def Balanced : Prop := ∀ i, (∫ Y, Y i ∂L.law) = L.tau

def surface (h : L.Balanced) : Surface w L.tau where
  weights := L.pos
  pos := L.tau_pos
  μ := L.law
  prob := inferInstance
  support := by rw [L.total]; exact L.support
  avg := h
  moments := L.finite_mul

end Level
end Subthree.Regular
