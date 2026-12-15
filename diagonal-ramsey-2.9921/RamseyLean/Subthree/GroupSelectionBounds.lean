import Subthree.GroupSelections

/-! The same power of the total number of matches bounds both the exact and approximate ordered counts. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}
variable {B : Fin d → ∀ i, L i → Finset (L i) → Prop}

lemma stage_selection_range (hu : R.Binary) (hv : S.Binary) (r : ℕ)
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    0 ≤ R.stageSelections S r B i w ∧
      R.stageSelections S r B i w ≤ paired (R.matchKernel S) i w ^ d := by
  rw [stage_picks hu hv,← found_eq hu hv,← Nat.cast_pow]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (picks_le _ _ _ Prod.fst
    (fun j => R.stage_inj S r (B j) i w) ?_)⟩
  exact fun _ t ht => ((stage_member R S t).mp ht).1

omit [∀ i, DecidableEq (L i)] in
lemma local_selection_range (hu : R.Binary) (hv : S.Binary)
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    0 ≤ R.localSelections S B i w ∧
      R.localSelections S B i w ≤ paired (R.matchKernel S) i w ^ d := by
  rw [localSelections,← found_eq hu hv,← Nat.cast_pow]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (picks_le _ _ _ id
    (fun _ => Set.injOn_id _) ?_)⟩
  exact fun _ _ ht => (mem_filter.mp ht).1

omit [∀ i, DecidableEq (L i)] in
lemma local_selection_square (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) :
    Loeb.Square (Loeb.draws R.μ) (R.localSelections S B) := by
  apply Bounded.mono (count_powers R S h d)
  refine Eventually.of_forall fun i => ?_
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  exact Weights.mean_mono _ fun w => pow_le_pow_left₀
    (local_selection_range hu hv B i w).1 (local_selection_range hu hv B i w).2 2

end Subthree.Frob.Lists
