import Subthree.ChaosCovariance

/-! Aggregate the polynomial second moment estimate over a finite split with its actual weights. -/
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
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}
open FactorTerm
open MeasureTheory Regular
variable {L N S T' : Type} [Fintype L] [Fintype N] [Fintype S] [Fintype T']
  {a : A} {e : ℕ} {c : ℝ} {ds : S → ℕ} {es : T' → ℕ}
  {f : Vec (I ⊕ J) → Vec L} {g : Vec (I ⊕ J) → Vec N}

theorem second_average {F : A → Vec (I ⊕ J) → Vec L}
    (hf : ∀ a, Expansion ds b (F a))
    (he : ∀ s t, D.law.mean
      (fun a => ‖U.deviation (Fin (ds s + ds t)) a (fun _ => 1)‖) ≤ ε) :
    D.law.mean (fun a => U.secondError a (F a)) ≤
      (Fintype.card S : ℝ)^2 * b^2 * ε := by
  apply (D.law.mean_mono fun a => U.second_bound a (hf a)).trans
  simp only [mean_finite,Weights.mean_scale]
  apply (sum_le_sum fun s _ => sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (he s t) (mul_self_nonneg b)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring


end Coordinates

end Subthree.Frob.Residual.Retain
