import Subthree.WickScale

/-! Identification of the weak limit of the Gram entry and of its common mixing law. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

variable {β : ProbabilityMeasure (Interval M)}

lemma Mixing.determines (hb : Mixing μ x β) : Determines (gramLimit μ x) (normalMix β) := by
  intro t _
  rw [normalMix_char]
  exact ⟨hb.trunc_limit t,hb.error_limit t⟩

include h in
theorem Mixing.weak (hb : Mixing μ x β) :
    Tendsto (entryLaw μ x) U (𝓝 (normalMix β)) := hb.determines.entry (h := h)

theorem Gaussian.mixture (hp : Gaussian h p) (hd : Diffuse μ x)
    (hu : Uniform (h.rows Bool) M) :
    ∃ β : ProbabilityMeasure (Interval M), Mixing μ x β ∧
      Tendsto (fun l => varianceLaw (h := h) hu (p l)) U (𝓝 β) ∧
      Tendsto (entryLaw μ x) U (𝓝 (normalMix β)) := by
  obtain ⟨β,hb,hv⟩ := mixing hd hp hu
  exact ⟨β,hb,hv,hb.weak (h := h)⟩

theorem Gaussian.identify (hp : Gaussian h p) (hd : Diffuse μ x)
    (hu : Uniform (h.rows Bool) M) {ν : ProbabilityMeasure ℝ}
    (ht : Tendsto (entryLaw μ x) atTop (𝓝 ν)) :
    ∃ β : ProbabilityMeasure (Interval M), ν = normalMix β := by
  obtain ⟨β,_,_,hw⟩ := hp.mixture hd hu
  exact ⟨β,tendsto_nhds_unique (ht.mono_left Nat.hyperfilter_le_atTop) hw⟩


end Wick

end Subthree.Frob
