import Subthree.Weighted

/-! Apply each exponential inequality to a normalized row. Transposition
then gives the estimate for overlaps on the second space. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology

namespace Weighted
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {μ : Weights W} {ν : Weights V} {ρ : Weights U}
  {L : W → V → ℝ} {M : V → U → ℝ} {b d s : ℝ}

variable {n k a A : ℝ}

def Tests (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (a A : ℝ) :=
  ∀ g : V → ℝ, (∀ y, |g y| ≤ 1) → μ.mean (fun i => exp (a*|action ν L g i|)) ≤ A

def ExpRows (μ : Weights W) (X : W → W → ℝ) (a A : ℝ) :=
  ∀ j, μ.mean (fun i => exp (a*|X j i|)) ≤ A

structure Control (μ : Weights W) (X : W → W → ℝ) (n b k a A : ℝ) : Prop where
  symm : ∀ i j, X i j = X j i
  pos : Positive μ X
  norm : Op μ μ X ((b/n)^2)
  diag : ∀ i, X i i ≤ k^2*n
  tail : ExpRows μ X (a/k) A

lemma Tests.rows (t : Tests μ ν L a A) (hk : 0 < k) (hn : 0 < n)
    (hs : n ≤ s) (hl : ∀ i y, |L i y| ≤ k*n) :
    ExpRows μ (gram ν L s) (a/k) A := by
  intro j
  have hp := hn.trans_le hs
  let g := fun y => L j y * (s*k)⁻¹
  have hg (y) : |g y| ≤ 1 := by
    rw [show g y = L j y/(s*k) from (div_eq_mul_inv _ _).symm,abs_div,
      abs_of_pos (mul_pos hp hk),div_le_iff₀ (mul_pos hp hk),one_mul,mul_comm s]
    exact (hl j y).trans (mul_le_mul_of_nonneg_left hs hk.le)
  have he (i) : a/k * |gram ν L s j i| = a * |action ν L g i| := by
    rw [gram_symm,gram_eq,action]
    simp only [g,← mul_assoc,Weights.mean_right,abs_mul,abs_inv,abs_div,
      abs_of_pos hp,abs_of_pos hk]
    ring
  simp_rw [he]
  exact t g hg

theorem Tests.control (t : Tests μ ν L a A) (hk : 0 < k) (hn : 0 < n)
    (hs : n ≤ s) (hl : ∀ i y, |L i y| ≤ k*n) (hb : 0 < b) (hop : Op μ ν L b) :
    Control μ (gram ν L s) n b k a A := by
  have hp := hn.trans_le hs
  refine ⟨gram_symm _ _ _,gram_positive _ _ _ hp,?_,?_,t.rows hk hn hs hl⟩
  · apply (hop.gram_bound hb s).weaken
    exact pow_le_pow_left₀ (div_pos hb hp).le (div_le_div_of_nonneg_left hb.le hn hs) _
  intro i
  apply (gram_diag ν hp hl i).trans
  apply (div_le_div_of_nonneg_left (sq_nonneg _) hn hs).trans
  rw [div_le_iff₀ hn]
  exact le_of_eq (by ring)

theorem both (t : Tests μ ν L a A) {B : ℝ} (r : Tests ν μ (flip L) a B)
    (hk : 0 < k) (hn : 0 < n) (hs : n ≤ s) (hl : ∀ i y, |L i y| ≤ k*n)
    (hb : 0 < b) (hop : Op μ ν L b) :
    Control μ (gram ν L s) n b k a A ∧
    Control ν (gram μ (flip L) s) n b k a B :=
  ⟨t.control hk hn hs hl hb hop,
   r.control hk hn hs (fun y i => hl i y) hb (hop.adj hb)⟩

theorem ExpRows.other {X : W → W → ℝ} (h : ExpRows μ X a A) (hs : ∀ i j, X i j = X j i)
    (j : W) : μ.mean (fun i => exp (a*|X i j|)) ≤ A := by
  simp_rw [show ∀ i, X i j = X j i from fun i => hs i j]
  exact h j

end Weighted
end Subthree
