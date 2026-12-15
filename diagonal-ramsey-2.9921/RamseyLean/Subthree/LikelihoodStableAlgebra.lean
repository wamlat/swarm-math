import Subthree.LikelihoodStableFactor

/-! Mean absolute stability is closed under finite sums and products of polynomial tests. -/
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

lemma Poly.change_measurable (hf : Poly f) (X : Sample) : Measurable (X.change f) :=
  continuous_abs.measurable.comp ((hf.eval_measurable X).sub (hf.eval_measurable X.capped))

lemma Stable.add (hf : Stable l f) (hg : Stable l g) :
    Stable l (fun s τ u => f s τ u + g s τ u) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro ε he
  filter_upwards [hf.2 _ (half_pos he),hg.2 _ (half_pos he)] with X hx hy
  apply Upper.weaken _ (add_halves ε).le
  apply (hx.add hy).mono ((hf.1.add hg.1).change_measurable X) (fun _ => abs_nonneg _)
  intro w
  change |X.eval f w + X.eval g w - (X.capped.eval f w + X.capped.eval g w)| ≤ _
  rw [add_sub_add_comm]
  exact abs_add_le _ _

lemma Stable.mul (h : ClampLimit l L) (hf : Stable l f) (hg : Stable l g) :
    Stable l (fun s τ u => f s τ u * g s τ u) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro ε he
  filter_upwards [hf.factor h hg.1 (half_pos he),hg.factor h hf.1 (half_pos he)] with X hx hy
  apply Upper.weaken _ (add_halves ε).le
  apply (hx.1.add hy.2).mono ((hf.1.mul hg.1).change_measurable X) (fun _ => abs_nonneg _)
  intro w
  have hh (a b c d : ℝ) : |a*b-c*d| ≤ |a-c| * |b| + |b-d| * |c| := by
    rw [show a*b-c*d = (a-c)*b+(b-d)*c by ring,← abs_mul,← abs_mul]
    exact abs_add_le _ _
  exact hh (X.eval f w) (X.eval g w) (X.capped.eval f w) (X.capped.eval g w)

end Chaos

end Subthree.Frob.Residual.Retain
