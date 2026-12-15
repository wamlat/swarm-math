import Subthree.RegressionSlice

/-! The cost of a full dyadic interval is uniform in the regression family and in the graph size. -/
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

variable (f : Fitted μ x J n r D B ε H K₁ ξ)

def price (r D B H K₁ q : ℝ) :=
  r*blockPrice D B (momentPrice q H) + 2*B^8*K₁*((H^2)^4*D^2)

lemma price_nonneg (hr : 0 ≤ r) (hd : 0 ≤ D) (ht : 0 ≤ K₁) (hq : 0 < q) :
    0 ≤ price r D B H K₁ q := by
  have hu := block_price (B := B) hd (moment_price hq H)
  unfold price
  positivity

variable [DecidableEq I] [DecidableEq J]

lemma interval_array (s : ∀ j, Spectrum (f.matrix j) 1) (hk : 0 < k)
    (hh : 0 < H) (ht : 0 ≤ K₁) :
    ∑ j, ‖array μ f.w*sliceProj (s j) (interval k)‖^2 ≤
      2*k*(K₁*((H^2)^4*D^2)) := by
  apply (interval_budget s (by positivity) f.bounded _).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fit_array f hh) ht) (by positivity)

theorem interval_mass (s : ∀ j, Spectrum (f.matrix j) 1) (hk : 0 < k)
    (hx : Projected μ x n q) (hh : 0 < H) (ht : 0 ≤ K₁)
    (ha : 0 < a) (ha' : a ≤ 1) (hv : scale n k ≤ a^64) :
    ∑ j, sliceMass (s j) (interval k) ≤ n^2*price r D B H K₁ q*a := by
  have hn := f.detection.prior.power
  have hu := block_price (B := B) (zero_le_one.trans f.detection.prior.unit)
    (moment_price hx.positive H)
  apply (sum_le_sum fun j _ => slice_estimate f j (s j) hk hx hh ha ha' hv).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hl := mul_le_mul_of_nonneg_right f.detection.count hu
  have hr := mul_le_mul_of_nonneg_left (interval_array f s hk hh ht)
    (by positivity : 0 ≤ B^8*(n/k))
  exact (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity)).trans_eq
    (by unfold price; field_simp)


end Middle

end Localize

end Residual

end Subthree.Frob
