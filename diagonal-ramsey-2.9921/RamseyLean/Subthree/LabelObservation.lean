import Subthree.TuplePrediction

/-! Sample one label proportionally to its entry, with a null outcome
for unused mass. Drop all tuples containing a null outcome. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

open Labels
variable {u : W → L → ℝ} {n k : ℕ} {C τ : ℝ} {r : W → W}

def capacity (n k : ℕ) := (↑(k*n) : ℝ)

omit [DecidableEq W] in
lemma capacity_pos (h : Family μ u n k C) : 0 < capacity n k :=
  Nat.cast_pos.mpr (Nat.mul_pos h.width h.power)

def readLabel (h : Family μ u n k C) (i : W) : Weights (Option L) where
  mass
    | none => 1 - (∑ l, u i l)/capacity n k
    | some l => u i l / capacity n k
  nonneg x := by
    cases x with
    | none =>
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (capacity_pos h),one_mul]
      exact h.length i
    | some l => exact div_nonneg (h.nonneg i l) (capacity_pos h).le
  total := by
    rw [Fintype.sum_option]
    dsimp only
    rw [← sum_div,sub_add_cancel]

def estimates (μ : Weights W) (z : W → W) (u : W → L → ℝ) (i : W) (l : L) :=
  project μ z (fun j => u j l) i

def monomial (u : W → L → ℝ) {d : ℕ} (b : Fin d → L) (i : W) := ∏ j, u i (b j)

def discrepancy (μ : Weights W) (z : W → W) (u : W → L → ℝ)
    {d : ℕ} (b : Fin d → L) (i : W) :=
  |project μ z (monomial u b) i - monomial (estimates μ z u) b i|

omit [DecidableEq W] in
lemma read_product (h : Family μ u n k C) (i : W) {d : ℕ} (b : Fin d → L) :
    (draws d (readLabel h i)).mass (some ∘ b) = monomial u b i / capacity n k ^ d := by
  change (∏ j, u i (b j) / capacity n k) = _
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

lemma estimate_read (h : Family μ u n k C) (z : W → W) (i : W) (l : L) :
    (predict μ z (readLabel h) i).mass (some l) = estimates μ z u i l / capacity n k := by
  change (law μ z i).mean (fun j => u j l / capacity n k) =
    (law μ z i).mean (fun j => u j l) / capacity n k
  simp only [div_eq_mul_inv,Weights.mean_right]

lemma estimate_product (h : Family μ u n k C) (z : W → W) (i : W) {d : ℕ}
    (b : Fin d → L) :
    (draws d (predict μ z (readLabel h) i)).mass (some ∘ b) =
      monomial (estimates μ z u) b i / capacity n k ^ d := by
  simp only [draws,Function.comp_apply,estimate_read,prod_div_distrib,prod_const,
    card_univ,Fintype.card_fin,monomial]

lemma predicted_product (h : Family μ u n k C) (z : W → W) (i : W) {d : ℕ}
    (b : Fin d → L) :
    (predict μ z (fun j => draws d (readLabel h j)) i).mass (some ∘ b) =
      project μ z (monomial u b) i / capacity n k ^ d := by
  rw [prediction]
  simp only [read_product,project,div_eq_mul_inv,Weights.mean_right]

lemma restrict_tuples (h : Family μ u n k C) (z : W → W) (d : ℕ) (i : W) :
    ∑ b : Fin d → L, discrepancy μ z u b i ≤
      errorAt μ z (readLabel h) d i * capacity n k ^ d := by
  classical
  let a := predict μ z (fun j => draws d (readLabel h j)) i
  let v := draws d (predict μ z (readLabel h) i)
  let F := fun b => |a.mass b - v.mass b|
  let e := fun b : Fin d → L => some ∘ b
  have he : Function.Injective e := by
    intro x y hx
    exact funext fun j => Option.some.inj (congrFun hx j)
  have ht : ∑ b ∈ univ.image e, F b ≤ ∑ b, F b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  rw [sum_image he.injOn] at ht
  have hp := pow_pos (capacity_pos h) d
  refine (div_le_iff₀ hp).mp ?_
  rw [sum_div]
  apply le_trans _ ht
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  unfold F a v e
  rw [estimate_product,predicted_product,← sub_div,abs_div,abs_of_pos hp]
  rfl

end Observe
end Subthree
