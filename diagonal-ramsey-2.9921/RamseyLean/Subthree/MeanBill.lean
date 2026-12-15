import Subthree.RunLinearNear

/-! Keep the actual mean squared length in the leading entropy cost. -/
noncomputable section
namespace Subthree.Ent.Normal
open Overlaps Real Finset Filter
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}
  {x : W → Vec I} {A K n B ε c δ D H p : ℝ}

lemma Shape.Safe.precise {S : Shape I} {u : Vec I}
    (hs : S.Safe K ε) (hu : ‖u‖ ≤ A) (ht : 0 ≤ t) (he : 0 < ε) :
    S.bill t u ≤ K^2/(2*ε) + t*‖u‖^2 + 1 + charge K ε t A * ‖S.mat*u‖^2 := by
  have hk := (norm_nonneg _).trans hs.size
  have ha := (norm_nonneg _).trans hu
  refine (hs.bound (le_refl ‖u‖) ht he).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  unfold Shape.charge
  gcongr

def meanBudget (K ε t A c m : ℝ) := K^2/(2*ε) + t*c + 1 + Shape.charge K ε t A * (K^2*m)

lemma bill_mean_precise (h : Quad.Fit μ x n A B) {S : Shape I} (hs : S.Safe K ε)
    (ht : 0 ≤ t) (he : 0 < ε) (hc : μ.mean (fun i => ‖x i‖^2) ≤ c) :
    μ.mean (fun i => S.bill t (x i)) ≤ meanBudget K ε t A c ‖Quad.momentMatrix μ x‖ := by
  refine (μ.mean_mono fun i => hs.precise (h.length i) ht he).trans ?_
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_scale,meanBudget]
  refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc ht)) le_rfl) ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Quad.action_mean μ x _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hs.size 2) (norm_nonneg _))

end Subthree.Ent.Normal
