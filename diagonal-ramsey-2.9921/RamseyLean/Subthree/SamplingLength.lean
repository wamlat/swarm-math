import Subthree.SamplingClique

/-! The graph history bound applies at every finite length. Choose a single squared logarithm, and round each block size up. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def rounds (n : ℕ) := ⌈(ell n)^2⌉₊

def blockSize (n : ℕ) := ⌈(eps n ^ 5)⁻¹⌉₊

def drawsCount (n : ℕ) := rounds n * blockSize n

lemma rounds_pos (n : ℕ) : 0 < rounds n :=
  Nat.ceil_pos.mpr (sq_pos_of_pos (ell_pos n))

lemma rounds_range (n : ℕ) :
    ell n ^ 2 ≤ (rounds n:ℝ) ∧ (rounds n:ℝ) ≤ 2*ell n ^ 2 := by
  have h := one_le_pow₀ (ell_one n) (n := 2)
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (sq_nonneg _)).le.trans (by linarith only [h])⟩

lemma blockSize_pos {n : ℕ} (hn : 0 < n) : 0 < blockSize n :=
  Nat.ceil_pos.mpr (inv_pos.mpr (pow_pos (eps_pos hn) 5))

lemma block_range {n : ℕ} (hn : 0 < n) :
    (eps n ^ 5)⁻¹ ≤ (blockSize n:ℝ) ∧ (blockSize n:ℝ) ≤ 2*(eps n ^ 5)⁻¹ := by
  have he := eps_pos hn
  have h : 1 ≤ (eps n ^ 5)⁻¹ :=
    (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ he.le (eps_le hn))
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ (eps n ^ 5)⁻¹)).le.trans
    (by linarith only [h])⟩

lemma rounds_slow : Slow (fun n => (rounds n:ℝ)) :=
  ((Slow.constant 2).mul (slow_ell.pow 2)).smaller
    (Eventually.of_forall fun n => ⟨Nat.cast_nonneg _,(rounds_range n).2⟩)


end Rates

end Subthree
