import Subthree.LikelihoodBoundedApprox

/-! Continuity and integrability for Gaussian polynomial tests and their bounded continuous transforms. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}

lemma Poly.standard_continuous (hf : Poly f) (v : Vec J) (T : Matrix I I ℝ) :
    Continuous (standardTest f v T) := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  unfold standardTest
  simp only [he]
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (reading_product_continuous v T (ds i))

lemma Poly.standard_integrable (hf : Poly f) (hL : 0 ≤ L) (hv : ‖v‖ ≤ L)
    (ht : ‖T‖ ≤ L) (hs : Tᵀ = T) : Integrable (standardTest f v T) (stdLaw (I ⊕ J)) := by
  obtain ⟨_,_,h⟩ := hf.normal_bound hL
  exact (h v T hv ht hs).1.mono' (hf.standard_continuous v T).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

lemma Poly.bounded_integrable (hf : Poly f) (v : Vec J) (T : Matrix I I ℝ) (hφ : BoundedTest φ) :
    Integrable (fun w => φ (standardTest f v T w)) (stdLaw (I ⊕ J)) := by
  obtain ⟨C,hC⟩ := hφ.2
  exact Integrable.of_bound (hφ.1.comp (hf.standard_continuous v T)).aestronglyMeasurable C
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (hC _))

end Chaos

end Subthree.Frob.Residual.Retain
