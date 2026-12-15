import Subthree.SurfaceBlock

/-! The second-order, rotation and angular identities force equal
positive coefficients without counting zeros of a transform. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Finset
open scoped Topology

namespace Tilt

lemma measurable_portion (k : ℕ) (c : ℝ) : Measurable (portion k c) := by
  have hh : Continuous (mean (Angular.law k)) :=
    continuous_iff_continuousAt.mpr fun s => ((Angular.beta k).diff s).continuousAt
  exact (continuous_id.mul (hh.comp (continuous_const.mul continuous_id))).measurable

end Tilt

namespace Surface
variable {m : ℕ} {w : Fin m → ℝ} {τ y : ℝ} {s : Finset (Fin m)} {i : Fin m}
    {k : ℕ} (S : Surface w τ)

def part (w : Fin m → ℝ) (i : Fin m) (s : Finset (Fin m)) (y : ℝ) :=
  quadratic (Rotating.test i s (w i) y)

def Angular : Prop :=
  ∀ i y (s : Finset (Fin m)) (k : ℕ), (∀ j, j ∈ s ↔ w j = y) →
    w i < y → s.card = k+1 →
    (∫ Y, Tilt.portion k ((1/w i - 1/y)/2) (part w i s y Y) ∂S.μ) = τ*w i

lemma part_meas : Measurable (part w i s y) := by unfold part quadratic; fun_prop

lemma part_pos (hxy : w i < y) :
    ∀ᵐ Y ∂S.μ, 0 < part w i s y Y := by
  filter_upwards [S.support] with Y hY
  rw [part,quadratic,Rotating.dot]
  exact add_pos_of_pos_of_nonneg (mul_pos (S.weights i) (hY.1 i))
    (mul_nonneg ((S.weights i).trans hxy).le (sum_nonneg fun j _ => (hY.1 j).le))

variable {S} (h : S.Conditions)

noncomputable def slice (ha : S.Angular) (hs : ∀ j, j ∈ s ↔ w j = y)
    (hxy : w i < y) (hn : s.card = k+1) :
    Tilt.Slice k (w i) y τ
      (Tilt.excess ((k:ℝ)+1) (w i) y (Rotating.L w (τ-1)) ((rotate h).B i)) where
  law := S.μ.map (part w i s y)
  prob := (Measure.isProbabilityMeasure_map_iff part_meas.aemeasurable).mpr inferInstance
  pos := (ae_map_iff part_meas.aemeasurable measurableSet_Ioi).mpr (S.part_pos hxy)
  first := by
    rw [integral_map part_meas.aemeasurable (by fun_prop),part,S.first,Rotating.total,hn]
    push_cast
    rw [mul_comm y]
  partialMean := by
    rw [integral_map part_meas.aemeasurable (Tilt.measurable_portion _ _).aestronglyMeasurable]
    exact ha i y s k hs hxy hn
  second := by
    rw [integral_map part_meas.aemeasurable (by fun_prop),
      integral_map part_meas.aemeasurable (by fun_prop),part,
      block_second h hs hxy (show (s.card:ℝ) = (k:ℝ)+1 by rw [hn]; push_cast; rfl),
      S.first,Rotating.total,hn]
    push_cast
    rw [mul_comm y]
  square := by
    rw [integrable_map_measure (by fun_prop) part_meas.aemeasurable]
    exact (S.second _).1

include h in
lemma impossible (ha : S.Angular) {i j : Fin m} (hy : w i < w j) : False := by
  let s := Finset.univ.filter (fun l => w l = w j)
  have hs (l) : l ∈ s ↔ w l = w j := by simp [s]
  have hh := Finset.card_pos.mpr (show s.Nonempty from ⟨j,(hs j).mpr rfl⟩)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, s.card = k+1 := ⟨s.card-1,by omega⟩
  have hn : (s.card:ℝ) = (k:ℝ)+1 := by rw [hk]; push_cast; rfl
  have hb := (rotate h).submatrix hs (S.weights j) hy hn (by positivity)
  have he := slice h ha hs hy hk
  have ht : 1+(τ-1) = τ := by ring
  have ht' : 0 < 1+(τ-1) := by rw [ht]; exact S.pos
  apply Tilt.incompatible ht' (S.weights i) hy hb
  rw [ht]
  exact he

include h in
theorem equal (ha : S.Angular) (i j : Fin m) : w i = w j :=
  le_antisymm (le_of_not_gt (impossible h ha)) (le_of_not_gt (impossible h ha))

end Surface
end Subthree.Regular
