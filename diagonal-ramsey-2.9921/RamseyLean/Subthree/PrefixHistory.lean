import Subthree.PrefixBound

/-! One countable product records the exact limiting data of every finite prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}

def Consistent (H : History) : Prop :=
  (∀ r k, k < (H r).size → (H r).entry k ≠ 0) ∧
  ∀ r s (h : r ≤ s), (H r).size ≤ (H s).size ∧ ∀ k, truncate h ((H s).entry k) = (H r).entry k

def Captures (B : Input μ n) (Y : Point (Pair W) → Ω) (H : Ω → History) : Prop :=
  ∀ r, Recorded μ Y (snapshot B r) (fun ω => H ω r)

theorem history_exact (B : Input μ n) : Captures B (history B) id := by
  intro r
  refine ⟨measurable_pi_apply r,?_⟩
  apply fixed_tight (Lists.count_square (lists B r true) (lists B r false) rfl)
  intro M
  refine ⟨boundedSet r ⌈M⌉₊,Eventually.of_forall fun i w hh => snapshot_bound ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold active
  rw [Lists.found_eq (binary B r true) (binary B r false)]
  exact hh.trans (Nat.le_ceil _)

theorem Captures.consistent (h : Captures B Y H) :
    ∀ᵐ x ∂pairLaw μ, Consistent (H (Y x)) := by
  filter_upwards [ae_all_iff.mpr (fun r => (h r).exact_value)] with x hx
  constructor
  · intro r
    obtain ⟨i,hi⟩ := (hx r).exists
    rw [← hi]
    exact fun _ hk => snapshot_ne hk
  intro r s hrs
  obtain ⟨i,hi,hj⟩ := ((hx r).and (hx s)).exists
  rw [← hi,← hj]
  exact ⟨size_mono B hrs _,entry_extend B hrs _⟩

end Subthree.Frob.Prefix
