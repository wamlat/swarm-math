import Subthree.FourthArray

/-! Separate the coefficient cost from the projected fourth moment before summing over regression blocks. -/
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

variable {w : ℝ}

lemma product_young (hC : 0 ≤ C) (hn : 0 < n) (hd : 0 < d)
    (hb : b^2 ≤ n*(C*a^8/d)) : b*w ≤ a^4*(C+n/d*w^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_right hb (sq_nonneg w)).trans
  calc
    _ = (a^4)^2*(C*(n/d*w^2)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hh : 0 ≤ n/d*w^2 := by positivity
      exact (mul_le_mul (le_add_of_nonneg_right hh) (le_add_of_nonneg_left hC)
        hh (add_nonneg hC hh)).trans_eq (sq _).symm

lemma fourth_linear (ha : 0 < a) (hu : 0 ≤ u) (hs : s^4 ≤ a^4*u) :
    s ≤ a*(1+u) := by
  rw [← div_le_iff₀' ha]
  rcases le_total (s/a) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right hu)
  have he : (s/a)^4 ≤ u := by
    rw [div_pow,div_le_iff₀' (by positivity)]
    exact hs
  exact (le_self_pow₀ h (by decide : 4 ≠ 0)).trans
    (he.trans (le_add_of_nonneg_left zero_le_one))

lemma cycle_scale (hC : 0 ≤ C) (hn : 0 < n) (hd : 0 < d)
    (hb : b^2 ≤ n*(C*a^8/d)) (ha : 0 < a) (hs : s^4 ≤ B^8*(b*w)) :
    s ≤ a*(1+B^8*(C+n/d*w^2)) := by
  apply fourth_linear ha (by positivity)
  exact (hs.trans (mul_le_mul_of_nonneg_left (product_young hC hn hd hb)
    (by positivity))).trans_eq (by ring)


end Middle

end Localize

end Residual

end Subthree.Frob
