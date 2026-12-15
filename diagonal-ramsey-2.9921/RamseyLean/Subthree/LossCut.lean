import Subthree.RunLossCauchy

/-! Delete the columns with a large response from the second row list. The threshold decreases to zero. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

omit [DecidableEq V] [Fintype I] in
def highColumns (μ : Weights W) (L : W → V → ℝ) (g : W → I → ℝ) (δ : ℝ) (l : I) :=
  univ.filter (fun y => δ < signal μ L g y l)

omit [DecidableEq V] [Fintype I] in
lemma mem_high (μ : Weights W) (L : W → V → ℝ) (g : W → I → ℝ)
    (δ : ℝ) (l : I) (y : V) :
    y ∈ highColumns μ L g δ l ↔ δ < signal μ L g y l := by simp [highColumns]

lemma tolerance_le (k : ℕ) : Ultra.allowance k ≤ 1 := by
  unfold Ultra.allowance
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

lemma tolerance_anti : Antitone Ultra.allowance := by
  intro k m h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

omit [DecidableEq V] [Fintype I] in
lemma high_mono (μ : Weights W) (L : W → V → ℝ) (g : W → I → ℝ) (l : I) :
    Monotone fun k => highColumns μ L g (Ultra.allowance k) l := by
  intro k m h y hy
  exact (mem_high ..).mpr ((tolerance_anti h).trans_lt ((mem_high ..).mp hy))

omit [Fintype W] in
lemma loss_compl (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (S : Finset V) (i j : W) :
    Weighted.gram ν L r i j - masked ν L r S i j = masked ν L r Sᶜ i j := by
  rw [← loss_full,masked,masked,masked,← sub_div,compl_eq_univ_sdiff,
    sum_sdiff_eq_sub (subset_univ S)]

end Subthree.Labels
