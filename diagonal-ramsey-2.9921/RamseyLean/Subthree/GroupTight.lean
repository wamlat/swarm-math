import Subthree.GroupDiscrete

/-! A bounded second moment of a controlling size gives eventual equality of any encoding with finite sublevel sets. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {D : Type} [Nonempty D] {s : ∀ i, W i → D}

lemma fixed_meas [Countable D] [MeasurableSpace D] (s : ∀ i, W i → D) :
    Measurable (fixedValue s) := by
  intro T _
  by_cases ht : Classical.choice ‹Nonempty D› ∈ T
  · have hm := (fixed_preimage s Tᶜ (by simpa using ht)).compl
    rwa [Set.preimage_compl,compl_compl] at hm
  exact fixed_preimage _ _ ht

variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

theorem fixed_tight {K : ∀ i, W i → ℝ} (hk : Square μ K)
    (hs : ∀ M : ℝ, ∃ T : Finset D, ∀ᶠ i in U, ∀ w, K i w ≤ M → s i w ∈ T) :
    ∀ᵐ x ∂law μ, ∀ᶠ i in U, s i (x.val i) = fixedValue s x := by
  filter_upwards [hk.converges] with x hx
  obtain ⟨M,hM⟩ := exists_gt (value K x)
  obtain ⟨T,ht⟩ := hs M
  apply fixed_finite (T := T)
  filter_upwards [ht,hx.eventually (ge_mem_nhds hM)] with i hi hj using hi _ hj

theorem fixed_nat {s : ∀ i, W i → ℕ} (hs : Square μ (fun i w => (s i w:ℝ))) :
    ∀ᵐ x ∂law μ, ∀ᶠ i in U, s i (x.val i) = fixedValue s x := by
  apply fixed_tight hs
  exact fun M => ⟨range (⌈M⌉₊ + 1),Eventually.of_forall fun i w h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (h.trans (Nat.le_ceil _))))⟩

end Subthree.Frob.Loeb
