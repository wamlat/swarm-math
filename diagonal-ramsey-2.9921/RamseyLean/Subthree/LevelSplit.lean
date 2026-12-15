import Subthree.LevelSurface

/-! Separate the energy of a block and its angular variable. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}
namespace Level
open Rescale.Cut
variable (L : Level w) {s : Finset (Fin m)} {i : Fin m} {y : ℝ}

def full (q : Info s) := q.1 + energy q.2
def share (q : Info s) := L.z * (q.1/full q)
def exterior (q : Info s) := ∑ j : (↥sᶜ), L.z * (energyAt j q.2 / full q) / w j

lemma full_meas : Measurable (full (s := s)) :=
  measurable_fst.add (energy_meas.comp measurable_snd)

lemma share_meas : Measurable (L.share (s := s)) :=
  measurable_const.mul (measurable_fst.div full_meas)

lemma exterior_meas : Measurable (L.exterior (s := s)) := by
  unfold exterior
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (((at_meas j).comp measurable_snd).div full_meas)).div_const _

lemma sub_energy (s : Finset (Fin m)) (x : Fin m → ℝ) :
    energy (sub s x) = ∑ j ∈ s, energyAt j x := by
  rw [← sum_at,← Finset.sum_coe_sort s]
  rfl

lemma full_eq (s : Finset (Fin m)) (x : Fin m → ℝ) : full (info s x) = energy x := by
  rw [full,info]
  simp only [sub_energy,Finset.sum_add_sum_compl,sum_at]

lemma exterior_eq (s : Finset (Fin m)) (x : Fin m → ℝ) :
    L.exterior (info s x) = ∑ j ∈ sᶜ, L.point x j := by
  rw [exterior,← Finset.sum_coe_sort sᶜ]
  simp only [full_eq]
  rfl

lemma point_eq (x : Fin m → ℝ) (i : Fin m) :
    w i * L.point x i = L.z * (energyAt i x / energy x) :=
  mul_div_cancel₀ _ (L.pos _).ne'

lemma share_eq (s : Finset (Fin m)) (x : Fin m → ℝ) :
    L.share (info s x) = ∑ j ∈ s, w j * L.point x j := by
  simp_rw [share,full_eq,L.point_eq,← Finset.mul_sum,← Finset.sum_div]
  rw [info]
  simp only [sub_energy]

lemma portion_eq (i : s) (x : Fin m → ℝ) :
    L.share (info s x) * ratio i (sub s x) = w i * L.point x i := by
  rw [L.point_eq,share,full_eq,ratio]
  change L.z * (energy (sub s x) / energy x) *
    (energyAt i.val x / energy (sub s x)) = _
  rcases (Rescale.nonneg (sub s x)).eq_or_lt with h|h
  · have he : energyAt i.val x = 0 := le_antisymm
      ((energy_bound i (sub s x)).trans h.ge) (by unfold energyAt; positivity)
    rw [he]
    ring
  rw [div_eq_mul_inv (energy (sub s x)),div_eq_mul_inv (energyAt _ _),
    div_eq_mul_inv (energyAt _ _)]
  field_simp

lemma part_eq (hi : i ∉ s) (hw : ∀ j ∈ s, w j = y) (Y : Fin m → ℝ) :
    Surface.part w i s y Y = ∑ j ∈ insert i s, w j * Y j := by
  rw [Surface.part,quadratic,Rotating.dot,Finset.sum_insert hi,Finset.mul_sum]
  exact congrArg (w i * Y i + ·) (Finset.sum_congr rfl fun j hj => by rw [hw j hj])

lemma part_eq' (hi : i ∉ s) (hw : ∀ j ∈ s, w j = y) (x : Fin m → ℝ) :
    Surface.part w i s y (L.point x) = L.share (info (insert i s) x) := by
  rw [L.share_eq,part_eq hi hw]

end Level
end Subthree.Regular
