import Subthree.RunUniformGaussian

/-! Rotate the quadratic coordinates and leave the linear coordinates unchanged. The resulting full vector still has the product Gaussian law. -/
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
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}

def Sample.turnAll (w : X.Ω) : X.Ω := Sum.elim (X.rotate w) (fun j => w (.inr j))

lemma Sample.turnAll_meas : Measurable X.turnAll := by
  refine Measurable.of_eval ?_
  rintro (i|j)
  · exact X.rotate_meas i
  exact measurable_pi_apply _

lemma Sample.turnAll_gaussian :
    GaussianCoordinates X.law (fun i w => X.turnAll w i) := by
  refine ⟨fun i => (measurable_pi_apply i).comp X.turnAll_meas,?_⟩
  intro u
  let z := fun i => u (.inl i)
  let y := Sum.elim (Ent.Normal.turn X.q.Qᵀᵀ z) (fun j => u (.inr j))
  have hh := (standard_coordinates (X.I ⊕ X.J)).laplace y
  simp only [Fintype.sum_sum_type,turnAll,Sum.elim_inl,Sum.elim_inr,rotate,turn_pair]
  simpa only [Fintype.sum_sum_type,y,z,Sum.elim_inl,Sum.elim_inr,
    Matrix.transpose_transpose,turn_square X.q.ortho] using hh

theorem Sample.turnAll_law : X.law.map X.turnAll = X.law := by
  have ht := X.turnAll_gaussian
  have he := ht.independent.map_fun_eq_pi_map (fun i => (ht.meas i).aemeasurable)
  simpa only [ht.margin] using! he

end Chaos

end Subthree.Frob.Residual.Retain
