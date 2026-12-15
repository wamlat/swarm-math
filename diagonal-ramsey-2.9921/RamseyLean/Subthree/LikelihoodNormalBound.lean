import Subthree.LikelihoodUpperSum

/-! One bound per fixed test and norm cap controls the absolute integral over every Gaussian reference space. -/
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

def standardTest (f : ScalarTest) (b : Vec J) (T : Matrix I I ℝ) (w : I ⊕ J → ℝ) :=
  f (‖b‖^2) (powerTrace T) (reading b T w)

lemma Poly.normal_bound (hf : Poly f) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (b : Vec J) (T : Matrix I I ℝ), ‖b‖ ≤ L → ‖T‖ ≤ L → Tᵀ = T →
        Upper (stdLaw (I ⊕ J)) (fun w => |standardTest f b T w|) C := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  obtain ⟨M,hM,hb⟩ := box_bound L hc
  refine ⟨max (∑ i, M * productLimit L (ds i) 1) 0,le_max_right _ _,?_⟩
  intro I J _ _ _ b T hu ht hs
  have hh (i : A) := hb i _ (in_box hu ht)
  have hx (i : A) : Upper (stdLaw (I ⊕ J))
      (fun w => |((ds i).map (reading b T w)).prod|) (productLimit L (ds i) 1) := by
    simpa only [pow_one] using reading_product hL hu ht hs (ds i) 1
  simp only [standardTest,he]
  exact (Upper.linear (F := fun i w => ((ds i).map (reading b T w)).prod) hx
    (fun i => (reading_product_continuous b T (ds i)).measurable) hM hh).weaken
    (le_max_left _ _)

end Chaos

end Subthree.Frob.Residual.Retain
