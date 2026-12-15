import Subthree.ChaosScale

/-! A polynomial whose reference covariance is controlled has small action on every allowed column projection. -/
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

def tested (F : A → Vec (I ⊕ J) → Vec (Shape J (I × I) p q))
    (x : A → V → Vec J) (T : A → V → Vec (I × I)) :=
  term D (fun a w => √((m:ℝ)^(p+q)) • F a (U.normalized a w)) x T

def referenceOp (a : A) (F : Vec (I ⊕ J) → Vec (Shape J (I × I) p q)) (b : ℝ) :=
  Op ((m:ℝ)^(p+q) • U.referenceSecond a F) b

theorem tested_top (ν : Weights V) (F : A → Vec (I ⊕ J) → Vec (Shape J (I × I) p q))
    (x : A → V → Vec J) (T : A → V → Vec (I × I))
    (hk : 2 ≤ p+q) (hb : 0 ≤ b) (hc : 0 ≤ C) (ho : ∀ a, U.referenceOp a (F a) b)
    (hf : D.law.mean (fun a => U.secondError a (F a)) ≤ ε)
    (hx : ∀ a, pairMoment ν m (x a) p ≤ C^2) (ht : ∀ a, pairMoment ν m (T a) q ≤ C^2) :
    Top (encode μ ν (U.tested F x T)) ((m:ℝ)^2) (C*(ε+b/m)) := by
  have hm : 1 ≤ (m:ℝ) := by
    have h : 0 < m := by exact_mod_cast U.size
    exact_mod_cast h
  unfold tested
  intro _ _ Y hy hY
  refine term_top D ν (fun a w => √((m:ℝ)^(p+q)) • F a (U.normalized a w)) x T (N := fun a => (m:ℝ)^(p+q) • U.referenceSecond a (F a))
    hk hm hb hc ho ?_ hx ht Y hy hY
  simp only [rescaled_err _ _ _ (by positivity : 0 ≤ (m:ℝ)^(p+q)),Weights.mean_scale]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hf (by positivity)


end Coordinates

end Subthree.Frob.Residual.Retain
