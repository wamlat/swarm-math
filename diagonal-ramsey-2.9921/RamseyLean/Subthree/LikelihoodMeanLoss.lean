import Subthree.LikelihoodNormalBound

/-! Average a uniform Gaussian bound with the exact weighted moment discrepancy at weight one. -/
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
variable {q : ℕ}

lemma mean_shift (ν : Weights V) (f : V → ℝ) (r : ℝ) :
    ν.mean f + r = ν.mean (fun v => f v + r) := by rw [Weights.mean_add,Weights.mean_const]

lemma loss_bound (ν : Weights V) (F : A → V → Vec (I ⊕ J) → ℝ) (s : A → V → ℝ)
    (hs : ∀ a v, s a v ≤ b) :
    μ.mean (fun w => ν.mean (fun v => F (D.tag w) v (U.normalized (D.tag w) w))) ≤
      U.loss ν (fun _ _ => 1) F s + b := by
  rw [D.total (fun a w => ν.mean (fun v => F a v (U.normalized a w))),loss,mean_shift]
  apply D.law.mean_mono
  intro a
  rw [Weights.mean_comm (D.part a) ν (fun w v => F a v (U.normalized a w)),mean_shift]
  apply ν.mean_mono
  intro v
  simp only [contrast,one_mul,Weights.mean_const]
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add_right (hs a v) _)

end Coordinates

end Subthree.Frob.Residual.Retain
