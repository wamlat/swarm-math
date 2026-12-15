import Subthree.LikelihoodDirectionIdentity

/-! Each linear and quadratic Gaussian coordinate is centered. The shift is the exact mean of the price test. -/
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
variable {z : X.J → ℝ} {s₀ : ℝ}

lemma Sample.linear_mean (z : X.J → ℝ) : HasMean X.law (X.linear z) 0 := by
  have hh (j : X.J) : HasMean X.law (fun w => z j * w (.inr j)) 0 := by
    have h₁ := HasMean.via (measurable_pi_apply (.inr j))
      ((standard_coordinates (X.I ⊕ X.J)).margin _) Ent.Normal.first
    simpa only [mul_zero] using! h₁.scale (z j)
  simpa only [sum_const_zero] using! HasMean.total hh

lemma Sample.rotate_law : X.law.map X.rotate = stdLaw X.I := by
  let v := fun (w : X.Ω) i => w (.inl i)
  have hl : X.law.map v = stdLaw X.I :=
    coordinates_law (e := (Sum.inl : X.I → X.I ⊕ X.J)) Sum.inl_injective
  change X.law.map (Ent.Normal.turn X.q.Qᵀ ∘ v) = _
  rw [← Measure.map_map (turn_meas _) (show Measurable v by unfold v; fun_prop),hl]
  exact Ent.Normal.turn_law X.q.ortho.transpose

lemma Sample.centered_mean (i : X.I) : HasMean X.law (X.centered i) 0 := by
  have hh := HasMean.via (measurable_pi_apply i)
    ((standard_coordinates X.I).margin i) Ent.Normal.square
  have hn := hh.via (Measurable.of_eval X.rotate_meas) X.rotate_law
  exact ((HasMean.const X.law 1).add (hn.scale (-1))).congr
    (fun w => by simp [centered,sub_eq_add_neg]) (by norm_num)

lemma Sample.price_mean (t c : ℝ) (p : ℕ) {z : X.J → ℝ}
    (hz : ∀ j, ‖X.v‖ * z j = X.v j ()) : X.expect (priceTest t p c) = c := by
  have h₁ := (HasMean.const X.law c).add ((X.linear_mean z).scale (t^2 * ‖X.v‖))
  have h₂ := HasMean.total fun i => (X.centered_mean i).scale (priceSlope t p (X.a i))
  exact ((h₁.add h₂).congr (g := X.eval (priceTest t p c))
    (fun w => (X.price_eval t c p hz w).symm) (b := c) (by simp)).value

end Chaos

end Subthree.Frob.Residual.Retain
