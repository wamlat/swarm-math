import Subthree.DyadicScale

/-! Reflection reduces the two endpoint costs to one finite geometric sum. -/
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

def tailPrice (l : ℕ) := 2*(ratio^l/(1-ratio))

lemma weight_sum (hl : 2*l ≤ N) :
    ∑ j ∈ Ico l (N+1-l), weight N j ≤ tailPrice l := by
  unfold weight tailPrice
  rw [sum_add_distrib,sum_Ico_reflect (fun j => ratio^j) l (show N+1-l ≤ N+1 by omega),
    show N+1-(N+1-l) = l by omega,← two_mul,geom_sum_Ico ratio_small.ne (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_pos ratio_pos _).le)
    (sub_nonneg.mpr ratio_small.le)

lemma tail_choice {C ξ : ℝ} (hξ : 0 < ξ) :
    ∃ l : ℕ, 2*ratio^l ≤ 1 ∧ C*tailPrice l ≤ ξ/2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_small
  have h₁ : Tendsto (fun l : ℕ => 2*ratio^l) atTop (nhds 0) := by
    simpa using ht.const_mul 2
  have h₂ : Tendsto (fun l : ℕ => C*tailPrice l) atTop (nhds 0) := by
    simpa [tailPrice] using ((ht.div_const (1-ratio)).const_mul 2).const_mul C
  exact ((h₁.eventually (ge_mem_nhds zero_lt_one)).and
    (h₂.eventually (ge_mem_nhds (half_pos hξ)))).exists


end Middle

end Localize

end Residual

end Subthree.Frob
