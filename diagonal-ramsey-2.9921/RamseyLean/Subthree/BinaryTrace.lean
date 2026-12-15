import Subthree.BinaryLists

/-! Trace control of the product error implies weak convergence
of the projected rounded counts. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe Padded
namespace Lists
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (L i)]

variable (R : Lists W L n) (S : Lists V L n)

theorem average_trace :
    TraceApprox n (fun m => (R.average m).counts (S.average m)) (R.counts S) := by
  have ht := allowance_limit.sqrt.mul_const (2*√(R.k:ℝ)*√(S.k:ℝ))
  rw [Real.sqrt_zero,zero_mul] at ht
  refine ⟨_,ht,fun m => ?_⟩
  filter_upwards [R.valid,S.valid] with i hr hs
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hr.power
  apply (div_le_iff₀ hp).mpr
  apply (factor_difference (R.matrix i) ((R.average m).matrix i) (S.matrix i)
    ((S.average m).matrix i)).trans
  have hR := rounded_error hr m
  have hS := rounded_error hs m
  apply (add_le_add (mul_le_mul hR (list_length (rounded_family hs m))
    (norm_nonneg _) (by positivity)) (mul_le_mul (list_length hr) hS
      (norm_nonneg _) (by positivity))).trans_eq
  conv_rhs => rw [← Real.sq_sqrt hp.le]
  ring

theorem average_weak (x : Space (Mats W V)) :
    Tendsto (fun m => ⟪project n (image ((R.average m).counts (S.average m))),x⟫)
      atTop (𝓝 ⟪project n (image (R.counts S)),x⟫) :=
  (R.average_trace S).weak (R.average_pair_bound S) x

end Lists
end Subthree.Frob
