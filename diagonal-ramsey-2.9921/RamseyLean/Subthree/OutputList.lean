import Subthree.ResponseWindow

/-! A uniform upper bound on the uncut signals and list estimates
for the cut signals. No weight is required to be strictly positive. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}
variable {δ M : ℝ}

lemma signal_cap (h : Bounds ν μ (Weighted.flip R) n b d)
    (hf : Family μ f n k C) (y : V) (l : I) : signal μ R f y l ≤ d*C := by
  have he : signal μ R f y l = μ.mean (fun i => (-R i y)*f i l) := by
    simp only [signal,Weights.mean,neg_mul,mul_neg,sum_neg_distrib]
  rw [he]
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  apply (μ.mean_mono fun i => mul_le_mul_of_nonneg_right
    ((neg_le_abs (R i y)).trans (h.size y i)) (hf.nonneg i l)).trans
  rw [Weights.mean_scale]
  have hd := h.pos
  exact (mul_le_mul_of_nonneg_left (hf.rare l) (by positivity)).trans_eq (by field_simp)

theorem output_family (h : Bounds ν μ (Weighted.flip R) n b d)
    (hl : Weighted.Op ν μ (Weighted.flip R) B) (hb : 0 ≤ B)
    (hf : Family μ f n k C) (ha : 0 < a) (hop : Op X (a/√(n:ℝ)))
    (hδ : 0 < δ) (hM : 0 < M) :
    Family ν (output δ M (response μ R X)) n (responseWidth k a (δ^2)⁻¹ d)
      (responseConstant B a (δ^2)⁻¹ d) :=
  response_family h hl hb hf.power hf.width hf.size ha hop (by positivity)
    (fun _ _ => div_nonneg (window_nn hδ hM _) hM.le)
    (fun _ _ => window_le hM _ _) (fun _ _ => window_bound hδ hM _)

lemma energy_diff (μ : Weights W) (f g : W → I → ℝ) (M : ℝ) :
    ‖rows μ f - M • rows μ g‖^2 =
      μ.mean (fun i => ∑ l, (f i l - M*g i l)^2) := by
  rw [norm_square]
  simp only [rows,Weights.mean,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    mul_left_comm M (√_),← mul_sub,mul_pow,Real.sq_sqrt (μ.nonneg _),mul_sum]

end Subthree.Frob
