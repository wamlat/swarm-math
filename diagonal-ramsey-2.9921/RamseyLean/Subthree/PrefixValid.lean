import Subthree.PrefixRead

/-! Compatibility is a measurable condition. It holds on almost every conditional sample. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
open Tensor.Rooted
variable [StandardBorelSpace Ω] [Nonempty Ω] {p : ℕ → Level W}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma consistent_meas (hm : Measurable H) : MeasurableSet {ω | Consistent (H ω)} := by
  unfold Consistent
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro r
    exact (measurable_pi_apply r |>.comp hm)
      (MeasurableSet.of_discrete (s := {T : Snapshot r | ∀ k, k < T.size → T.entry k ≠ 0}))
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun h => ?_
  exact (((measurable_pi_apply r).comp hm).prodMk ((measurable_pi_apply s).comp hm))
    (MeasurableSet.of_discrete (s := {z : Snapshot r × Snapshot s |
      z.1.size ≤ z.2.size ∧ ∀ k, truncate h (z.2.entry k) = z.1.entry k}))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Captures.meas (h : Captures B Y H) : Measurable H :=
  Measurable.of_eval fun r => (h r).meas

theorem Captures.valid (h : Captures B Y H) (p : ℕ → Level W)
    (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ᵐ ω ∂kernel μ p Y z, Consistent (H ω) :=
  on_fibres p hy (consistent_meas h.meas) h.consistent

theorem Captures.finite (h : Captures B Y H) (p : ℕ → Level W)
    (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ r, Integrable (fun ω => ((H ω r).size:ℝ)) (kernel μ p Y z) := by
  apply ae_all_iff.mpr
  intro r
  have ht := (h r).read (measurable_of_countable (fun T : Snapshot r => (T.size:ℝ)))
  exact ht.integrable (Lists.local_square (binary B r true) (binary B r false) rfl
    (Lists.firstIn (order B r))) p hy

end Subthree.Frob.Prefix
