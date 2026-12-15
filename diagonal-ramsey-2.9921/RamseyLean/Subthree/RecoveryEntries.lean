import Subthree.RecoveryCompare

/-! Read off the tensors of first, mixed third and quadratic fourth moments without increasing their norm. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)

def pluck (e : I × J ↪ K) (x : Vec K) := Matrix.of fun i j => x (e (i,j)) ()

lemma pluck_le (e : I × J ↪ K) (x : Vec K) : ‖pluck e x‖^2 ≤ ‖x‖^2 := by
  have h := sum_le_univ_sum_of_nonneg (s := univ.map e) (fun k => sq_nonneg (x k ()))
  rw [sum_map,Fintype.sum_prod_type] at h
  rw [squares,norm_square]
  exact h

def singles (I J : Type) : J × Unit ↪ (Unit → I ⊕ J) where
  toFun p _ := .inr p.1
  inj' := by
    intro a b h
    exact Prod.ext (Sum.inr.inj (congrFun h ())) (Subsingleton.elim _ _)

def triples (I J : Type) : J × (I × I) ↪ (Option Bool → I ⊕ J) where
  toFun p
    | none => .inr p.1
    | some true => .inl p.2.1
    | some false => .inl p.2.2
  inj' := by
    intro a b h
    exact Prod.ext (Sum.inr.inj (congrFun h none)) (Prod.ext
      (Sum.inl.inj (congrFun h (some true))) (Sum.inl.inj (congrFun h (some false))))

def quads (I J : Type) : (I × I) × (I × I) ↪ (Corners → I ⊕ J) where
  toFun p
    | (true,true) => .inl p.1.1
    | (true,false) => .inl p.1.2
    | (false,true) => .inl p.2.1
    | (false,false) => .inl p.2.2
  inj' := by
    intro a b h
    exact Prod.ext (Prod.ext (Sum.inl.inj (congrFun h (true,true)))
      (Sum.inl.inj (congrFun h (true,false)))) (Prod.ext
      (Sum.inl.inj (congrFun h (false,true))) (Sum.inl.inj (congrFun h (false,false))))

end Subthree.Frob.Residual.Retain
