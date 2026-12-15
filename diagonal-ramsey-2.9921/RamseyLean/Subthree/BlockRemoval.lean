import Subthree.RestrictedFit

/-! The total squared energy removed on paired diagonal blocks is bounded by their fourth moments. -/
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

lemma mean_fourth (μ : Weights W) (f : W → ℝ) :
    μ.mean f ^ 4 ≤ μ.mean (fun i => f i ^ 4) := by
  simp only [show 4 = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (Mixed.sq_mean μ f) 2).trans
    (Mixed.sq_mean μ (fun i => f i^2))

variable {p : L → Matrix I I ℝ} {l : L → Matrix J J ℝ}

lemma block_dual_fourth (hp : Blocks p d) (hl : Blocks l d) (Z : Vec (I × J))
    {v : Vec I} {u : Vec J} (hv : ‖v‖ ≤ B) (hu : ‖u‖ ≤ B) :
    (∑ j, ⟪kron (p j) (l j)*Z,prodVec v u⟫)^4 ≤
      B^8*(∑ j, ‖kron (p j) (l j)*Z‖^4) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (block_dual hp hl Z hv hu) 4
  rw [Even.pow_abs (by decide : Even 4),mul_pow,
    show ∀ t : ℝ, 0 ≤ t → √(√t)^4 = t from fun t ht => by
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt ht]] at he
  · exact he.trans_eq (by ring)
  positivity

lemma Restricted.fourth (h : Restricted μ n z x y A)
    (hp : Blocks p d) (hl : Blocks l d) (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hn : 0 < n) (hd : 0 < d) (ho : Op A (√(1/d))) (hz : Fourth μ z n C) (hC : 0 ≤ C) :
    ((∑ j, ‖kron (p j) (l j)*A‖^2)/n)^4 ≤
      B^8*(C*(scale n d^2 + 2*scale n d*((Fintype.card L:ℝ)*d/n))) := by
  rw [h.block_test hp hl,mul_div_cancel_left₀ _ hn.ne']
  apply (mean_fourth μ _).trans
  have hh := blocks_fourth (hp.prod hl) hn hd ho hz hC
  rw [Flat.sum_mean μ (fun i j => ‖kron (p j) (l j)*(A*z i)‖^4)] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B^8))
  rw [← Weights.mean_scale]
  exact μ.mean_mono fun i => block_dual_fourth hp hl _ (hx i) (hy i)


end Middle

end Localize

end Residual

end Subthree.Frob
