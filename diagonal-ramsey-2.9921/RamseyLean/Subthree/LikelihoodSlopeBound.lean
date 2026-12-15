import Subthree.LikelihoodPriceTail

/-! Compare a single clamped eigenvalue to a selected response of either sign. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}

lemma slope_bound_nn (ht : 0 ≤ t) (hu : t < 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (p : ℕ) :
    Regular.f (t*a) ≤ Regular.f (t*b) + 2*priceSlope t p a*(a-b) + priceTail t p*a^2 := by
  have hx := (mul_le_of_le_one_right ht ha.2).trans_lt hu
  have hy := (mul_le_of_le_one_right ht hb.2).trans_lt hu
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hx)).mp
  linear_combination price_tangent hx hy + slope_tail ht hu ha hb.1 p - (a-b)*slope_geom t a p

lemma slope_bound (ht : 0 ≤ t) (hu : t < 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ≤ 1) (p : ℕ) :
    Regular.f (t*a) ≤ Regular.f (t*max 0 b) + 2*priceSlope t p a*(a-b) + priceTail t p*a^2 := by
  have he := slope_bound_nn (b := max 0 b) ht hu ha
    ⟨le_max_left _ _,max_le zero_le_one hb⟩ p
  have hh := slope_nonneg ht ha.1 p
  exact he.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) (by positivity)) _) _)

end Chaos

end Subthree.Frob.Residual.Retain
