import Subthree.ChaosCrossBound

/-! Sum the entrywise cross moment formulas before taking the matrix norm. -/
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

theorem cross_expansion (a : A) (hf : Expansion ds b f) (hg : Expansion es c g) :
    ‖U.crossGap a f g‖ ≤ ∑ s, ∑ t, b*c*‖U.deviation (Fin (ds s+es t)) a (fun _ => 1)‖ := by
  obtain ⟨X,hx,hX⟩ := hf
  obtain ⟨Y,hy,hY⟩ := hg
  have he : U.crossGap a f g = ∑ s, ∑ t, U.crossGap a (X s) (Y t) := by
    ext i j
    have hi (s : S) (t : T') (_ : t ∈ univ) := U.cross_integrable a (hx s) (hy t) i j
    have hu (s : S) (_ : s ∈ univ) := integrable_finsetSum _ (hi s)
    simp only [crossGap,hX,hY,Matrix.of_apply,Matrix.sum_apply]
    simp only [sum_mul]
    simp only [mul_sum]
    rw [integral_finsetSum _ hu]
    simp only [mean_finite,integral_finsetSum _ (hi _),sum_sub_distrib]
  rw [he]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun s _ => (norm_sum_le _ _).trans
    (sum_le_sum fun t _ => U.cross_bound a (hx s) (hy t))


end Coordinates

end Subthree.Frob.Residual.Retain
