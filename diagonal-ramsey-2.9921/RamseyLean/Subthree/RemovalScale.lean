import Subthree.DiagonalStop

/-! Parametrize the dyadic scale by an upper bound for its sixty-fourth root. -/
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

def removalPrice (B C : ℝ) := 1+3*B^8*C

lemma removal_price (hC : 0 ≤ C) : 1 ≤ removalPrice B C :=
  le_add_of_nonneg_right (by positivity)

lemma large_cut (ha : 0 < a) (ha' : a ≤ 1) (hs : a ≤ s) (hC : 0 ≤ C)
    (hu : (a^8*s)^4 ≤ B^8*(C*(a^64*s+2*a^64*s))) :
    s ≤ removalPrice B C*a := by
  have hs' := ha.trans_le hs
  have h₁ : a^34*s*s ≤ (a^8*s)^4 := by
    calc
      _ = a^32*s^2*a^2 := by ring
      _ ≤ a^32*s^2*s^2 := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a^34*s)
  calc
    _ ≤ _ := h₁.trans hu
    _ = 3*B^8*C*s*a^64 := by ring
    _ ≤ 3*B^8*C*s*a^35 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ha.le ha' (by decide : 35 ≤ 64)) (by positivity)
    _ = a^34*s*(3*B^8*C*a) := by ring
    _ ≤ _ := by
      unfold removalPrice
      gcongr
      exact le_add_of_nonneg_left zero_le_one

lemma cut_cost (ha : 0 < a) (ha' : a ≤ 1) (hr : 0 ≤ r) (hu : r ≤ a^64)
    (hC : 0 ≤ C) (hb : (a^8*s)^4 ≤ B^8*(C*(r^2+2*r*s))) :
    s ≤ removalPrice B C*a := by
  rcases le_total s a with hs|hs
  · exact hs.trans (le_mul_of_one_le_left ha.le (removal_price hC))
  have h₀ := ha.trans_le hs
  have hl := (pow_le_pow_of_le_one ha.le ha' (by decide : 1 ≤ 64)).trans (by simpa using hs)
  apply large_cut ha ha' hs hC
  apply hb.trans
  rw [sq r]
  gcongr
  exact hu.trans hl


end Middle

end Localize

end Residual

end Subthree.Frob
