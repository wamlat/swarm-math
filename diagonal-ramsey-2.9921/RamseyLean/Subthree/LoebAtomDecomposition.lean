import Subthree.LoebTransformLaw

/-! Separate the lost variance as a Gaussian term and sum the nonnegative atom contributions. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

def diffuseVariance (V : ℝ) (c : ℕ → ℝ) := V - ∑' i, charge (c i)

lemma AtomBound.diffuse_nn (h : AtomBound V c) : 0 ≤ diffuseVariance V c :=
  sub_nonneg.mpr h.total

lemma AtomBound.account (h : AtomBound V c) :
    HasSum (fun i => (c i)^2/2) (V - diffuseVariance V c) := by
  rw [diffuseVariance,sub_sub_cancel]
  exact h.energy.hasSum

theorem AtomBound.decomposition (h : AtomBound V c) (t : ℝ) :
    ∃ z, HasSum (fun i => Marginal.atom (c i) t) z ∧
      logValue V c t = diffuseVariance V c*t^2/2 + z := by
  have hs := ((h.higher_summable t).hasSum).add (h.energy.hasSum.mul_right (t^2/2))
  refine ⟨(∑' i, higherAtom (c i) t) + (∑' i, charge (c i)) * (t^2/2),?_,?_⟩
  · simpa only [higherAtom,sub_add_cancel] using hs
  unfold logValue diffuseVariance
  ring

lemma atom_nonneg (h : a*t < 1) : 0 ≤ Marginal.atom a t := by
  have hh := log_le_sub_one_of_pos (sub_pos.mpr h)
  rw [Marginal.atom]
  linarith

lemma AtomBound.log_lower (h : AtomBound V c) (ht : c 0*t < 1) :
    Marginal.atom (c 0) t ≤ logValue V c t := by
  obtain ⟨z,hs,he⟩ := h.decomposition t
  rw [he]
  have hn := hs.summable.le_tsum 0 fun i _ => atom_nonneg (below_pole h ht i)
  rw [hs.tsum_eq] at hn
  exact hn.trans (le_add_of_nonneg_left (div_nonneg
    (mul_nonneg h.diffuse_nn (sq_nonneg _)) (by norm_num)))

end Subthree.Frob.Loeb
