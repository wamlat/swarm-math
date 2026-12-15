import Subthree.ClusterLocalCount

/-! All powers of the local and stage counts are controlled by the original match count, uniformly over the stages and predicates. -/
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

def localCount (R S : Lists W L n) (P : ∀ i, L i → Finset (L i) → Prop)
    (i : ℕ) (w : Loeb.Pair W i) : ℝ := (R.localSet S P i w).card

omit [∀ i, DecidableEq (L i)] in
lemma found_eq (hu : R.Binary) (hv : S.Binary) (i : ℕ) (w : Loeb.Pair W i) :
    ((R.found S i w).card:ℝ) = paired (R.matchKernel S) i w :=
  (Bits.total_count (hu i) (hv i) w).symm

lemma stage_range (hu : R.Binary) (hv : S.Binary) (r : ℕ)
    (P : ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    0 ≤ R.stageCount S r P i w ∧ R.stageCount S r P i w ≤ paired (R.matchKernel S) i w := by
  rw [stage_count hu hv,← found_eq hu hv]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (R.stage_le S r P i w)⟩

omit [∀ i, DecidableEq (L i)] in
lemma local_range (hu : R.Binary) (hv : S.Binary)
    (P : ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    0 ≤ R.localCount S P i w ∧ R.localCount S P i w ≤ paired (R.matchKernel S) i w := by
  rw [← found_eq hu hv,localCount]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_filter_le _ _)⟩

omit [∀ i, DecidableEq (L i)] in
lemma below_powers (R S : Lists W L n) (h : S.μ = R.μ) {f : ∀ i, Loeb.Pair W i → ℝ}
    (hf : ∀ i w, 0 ≤ f i w ∧ f i w ≤ paired (R.matchKernel S) i w) (d : ℕ) :
    Loeb.Square (Loeb.draws R.μ) (fun i w => f i w ^ d) := by
  apply Bounded.mono (count_powers R S h d)
  refine Eventually.of_forall fun i => ?_
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  exact Weights.mean_mono _ fun w => pow_le_pow_left₀ (pow_nonneg (hf i w).1 d)
    (pow_le_pow_left₀ (hf i w).1 (hf i w).2 d) 2

end Subthree.Frob.Lists
