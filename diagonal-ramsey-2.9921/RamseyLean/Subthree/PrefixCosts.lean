import Subthree.PrefixSlice

/-! For a fixed finite concatenation a common constant dominates the old tail parameters. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {r : ℕ} {I : Fin r → Type} [∀ j, Fintype (I j)]
  {a : Fin r → ℕ} {b : Fin r → ℝ} {f : ∀ j, W → I j → ℝ}

def collectCost (b : Fin r → ℝ) := (r:ℝ)^2 * ∑ j, b j

omit [∀ j, Fintype (I j)] in
lemma collect_le (hr : 0 < r) (hb : ∀ j, 0 < b j) (j : Fin r) : b j ≤ collectCost b := by
  have he : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (single_le_sum (f := b) (fun k _ => (hb k).le) (mem_univ j)).trans
    (le_mul_of_one_le_left (sum_nonneg fun k _ => (hb k).le) (one_le_pow₀ he))

lemma collect_moment (hr : 0 < r) (hb : ∀ j, 0 < b j) {p : ℕ} (hp : 0 < p) :
    (r:ℝ)^p * ∑ j, (b j * p)^p ≤ (collectCost b * p)^p := by
  have he : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 0 ≤ ∑ j, b j := sum_nonneg fun _ _ => (hb _).le
  have hl (j) : (b j * p)^p ≤ ((∑ i, b i) * p)^p :=
    pow_le_pow_left₀ (mul_nonneg (hb j).le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (single_le_sum (f := b) (fun _ _ => (hb _).le)
        (mem_univ j)) (Nat.cast_nonneg _)) _
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hl j) (by positivity : 0 ≤ (r:ℝ)^p)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,collectCost,sq,mul_assoc (r:ℝ),
    mul_assoc,mul_assoc,mul_pow (r:ℝ),mul_pow (r:ℝ)]
  gcongr
  exact le_self_pow₀ he hp.ne'

end Subthree.Labels
