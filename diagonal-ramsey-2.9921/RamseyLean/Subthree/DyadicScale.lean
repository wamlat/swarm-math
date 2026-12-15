import Subthree.IntervalMass

/-! A rational geometric majorant for the sixty-fourth root at both endpoints. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable {l j N : ℕ}

def ratio : ℝ := 127/128

lemma ratio_pos : 0 < ratio := by norm_num [ratio]

lemma ratio_small : ratio < 1 := by norm_num [ratio]

lemma ratio_power (j : ℕ) : 1/(2:ℝ)^j ≤ (ratio^j)^64 := by
  rw [show (1:ℝ) = 1^j by simp,← div_pow,← pow_mul,mul_comm j,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [ratio]) _

def weight (N j : ℕ) := ratio^j + ratio^(N-j)

lemma weight_pos (N j : ℕ) : 0 < weight N j :=
  add_pos (pow_pos ratio_pos _) (pow_pos ratio_pos _)

lemma weight_small (hl : 2*ratio^l ≤ 1)
    (hj : j ∈ Ico l (N+1-l)) : weight N j ≤ 1 := by
  obtain ⟨hj,hk⟩ := mem_Ico.mp hj
  apply le_trans _ hl
  rw [two_mul]
  exact add_le_add (pow_le_pow_of_le_one ratio_pos.le ratio_small.le hj)
    (pow_le_pow_of_le_one ratio_pos.le ratio_small.le (by omega : l ≤ N-j))

lemma middle_scale (hn : (2:ℝ)^N ≤ n) (hj : j ≤ N) :
    scale n ((2:ℕ)^j) ≤ weight N j^64 := by
  unfold scale weight
  push_cast
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply le_trans _ (pow_add_pow_le (pow_pos ratio_pos j).le (pow_pos ratio_pos (N-j)).le
    (by decide : 64 ≠ 0))
  apply add_le_add (ratio_power j)
  apply le_trans _ (ratio_power _)
  rw [div_le_div_iff₀ hn' (by positivity),← pow_add,Nat.add_sub_of_le hj,one_mul]
  exact hn


end Middle

end Localize

end Residual

end Subthree.Frob
