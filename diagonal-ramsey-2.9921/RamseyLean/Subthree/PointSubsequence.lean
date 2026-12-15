import Subthree.PointApproximate

/-! Choose one increasing subsequence with geometrically small errors almost everywhere. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Loeb
variable {F : ℕ → Ω → ℝ} {X : Ω → ℝ}

lemma choose_late {p : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in atTop, p n i) :
    ∃ φ, StrictMono φ ∧ ∀ n, p n (φ n) := by
  choose k hk using fun n => eventually_atTop.mp (h n)
  let φ : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (k 0) (fun m t => max (t+1) (k (m+1))) n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_left _ _)
  refine ⟨φ,hφ,fun n => hk n _ ?_⟩
  cases n
  · exact le_rfl
  exact le_max_right _ _

theorem fast_subsequence [IsFiniteMeasure P] (hm : ∀ n, Measurable (F n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0)) :
    ∃ φ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, F (φ n) ω < speed n ^ 2 := by
  let A (n i : ℕ) := {ω | speed n ^ 2 ≤ dist (F i ω) (0:ℝ)}
  have hl := tendstoInMeasure_of_tendsto_ae (g := fun _ => 0)
    (fun n => (hm n).aestronglyMeasurable) ht
  have he (n : ℕ) : ∀ᶠ i in atTop, P.real (A n i) < speed n :=
    (tendstoInMeasure_iff_measureReal_dist.mp hl _ (pow_pos (speed_pos n) 2)).eventually
      (gt_mem_nhds (speed_pos n))
  obtain ⟨φ,hφ,hp⟩ := choose_late he
  have hh : (∑' i, P (A i (φ i))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top speed_sum (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((hp n).le.trans (le_add_of_nonneg_right (speed_pos n).le))
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_eventually_notMem (s := fun n => A n (φ n)) hh] with ω hω
  filter_upwards [hω] with n hn
  exact lt_of_le_of_lt (le_abs_self _) (by simpa only [A,Set.mem_ofPred_eq,Real.dist_eq,
    sub_zero,not_le] using hn)

end Subthree.Frob.Prefix
