import Subthree.LikelihoodReadingDistance

/-! Couple both trials to the same standard Gaussian input and measure their absolute discrepancy. -/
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
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

abbrev Sample.law := stdLaw (X.I ⊕ X.J)

abbrev Sample.eval (f : ScalarTest) := standardTest f X.v X.matrix

def Sample.change (f : ScalarTest) (w : X.I ⊕ X.J → ℝ) :=
  |X.eval f w - X.capped.eval f w|

def Stable (l : Filter Sample) (f : ScalarTest) :=
  Poly f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X in l, Upper X.law (X.change f) ε

lemma Stable.coefficient (h : ClampLimit l L) {c : Parameters → ℝ} (hc : Continuous c) :
    Stable l (fun s τ _ => c (parameters s τ)) := by
  refine ⟨?_,?_⟩
  · simpa only [List.map_nil,List.prod_nil,mul_one] using Poly.single [] hc
  intro ε he
  filter_upwards [(h.coeff_limit hc).eventually (Metric.ball_mem_nhds _ he)] with X hx
  rw [Real.dist_eq,sub_zero] at hx
  exact Upper.of_mean (HasMean.const X.law |c X.params - c X.capped.params|) hx.le

lemma Stable.fixed (l : Filter Sample) (r : ℝ) :
    Stable l (fun _ _ _ => r) := by
  refine ⟨Poly.fixed r,fun ε he => Eventually.of_forall fun X => ?_⟩
  exact Upper.of_mean (HasMean.const X.law |r-r|) (by simpa using he.le)

end Chaos

end Subthree.Frob.Residual.Retain
