import Subthree.LikelihoodReadingMoments

/-! Repeated Cauchy bounds give a uniform estimate on every fixed product of the readings. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable [DecidableEq I] {b : Vec J} {T : Matrix I I ℝ}

def productLimit (L : ℝ) : List ℕ → ℕ → ℝ
  | [],_ => 1
  | d::ds,p => momentLimit L d (p*2) + productLimit L ds (p*2)

lemma reading_product_continuous (b : Vec J) (T : Matrix I I ℝ) (ds : List ℕ) :
    Continuous (fun w => (ds.map (reading b T w)).prod) := by
  induction ds with
  | nil => simp; exact continuous_const
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (reading_continuous b T d).mul ih

lemma reading_product (hL : 0 ≤ L) (hb : ‖b‖ ≤ L) (ht : ‖T‖ ≤ L) (hs : Tᵀ = T)
    (ds : List ℕ) (p : ℕ) :
    Upper (stdLaw (I ⊕ J)) (fun w => |(ds.map (reading b T w)).prod|^p) (productLimit L ds p) := by
  induction ds generalizing p with
  | nil =>
    simp only [List.map_nil,List.prod_nil,abs_one,one_pow,productLimit]
    exact Upper.of_mean (HasMean.const _ 1) le_rfl
  | cons d ds ih =>
    rw [productLimit]
    apply ((reading_power hL hb ht hs d (p*2)).add (ih (p*2))).mono
      (f₂ := fun w => |((d::ds).map (reading b T w)).prod|^p)
      (((reading_product_continuous b T (d::ds)).abs.pow p).measurable)
      (fun _ => by positivity)
    intro w
    rw [List.map_cons,List.prod_cons,abs_mul,mul_pow,pow_mul,pow_mul]
    exact (show ∀ x y : ℝ, x*y ≤ x^2+y^2 from fun x y => by nlinarith [sq_nonneg (x-y)]) _ _

end Chaos

end Subthree.Frob.Residual.Retain
