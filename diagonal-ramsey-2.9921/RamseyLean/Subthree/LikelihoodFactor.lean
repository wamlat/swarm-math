import Subthree.LikelihoodJointTurn

/-! Linear translations and diagonal width changes act on disjoint coordinates. Their relative entropies therefore add. -/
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

def Sample.translation (t : ℝ) : X.Ω :=
  Sum.elim (fun _ => 0) (fun j => t * X.v j ())

def Sample.scales (b : X.I → ℝ) : X.Ω := Sum.elim b (fun _ => 1)

def Sample.factor (t : ℝ) (b : X.I → ℝ) (w : X.Ω) :=
  slide (X.translation t) (X.turnAll w) * stretch (X.scales b) (X.turnAll w)

lemma Sample.scale_pos {b : X.I → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ i, 0 < X.scales b i := by
  rintro (i|j)
  · exact hb i
  exact zero_lt_one

lemma Sample.surplus_zero (t : ℝ) (b : X.I → ℝ) :
    surplus (X.scales b) (X.translation t) = 0 := by
  simp [surplus,gain,Fintype.sum_sum_type,translation,scales]

lemma Sample.rent_eq (t : ℝ) (b : X.I → ℝ) :
    rent (X.scales b) (X.translation t) =
      t^2 * ‖X.v‖^2/2 + ∑ i, fee (b i) := by
  have hu : fee 1 = 0 := by simp [fee]
  simp only [rent,Fintype.sum_sum_type,translation,scales,Sum.elim_inl,Sum.elim_inr,mul_zero,
    zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,hu,one_pow,one_mul,zero_add,mul_pow,
    ← Finset.sum_div,← mul_sum,squares]
  exact add_comm _ _

theorem Sample.factor_cost (t : ℝ) {b : X.I → ℝ} (hb : ∀ i, 0 < b i) :
    Cost X.law (X.factor t b) 1 (t^2 * ‖X.v‖^2/2 + ∑ i, fee (b i)) := by
  have hh := Ent.Normal.integral (X.translation t) (X.scale_pos hb)
  rw [X.surplus_zero,Real.exp_zero,zero_add,one_mul,X.rent_eq] at hh
  exact Cost.via (T := X.turnAll) (h := fun w => slide (X.translation t) w * stretch (X.scales b) w)
    X.turnAll_meas X.turnAll_law hh

end Chaos

end Subthree.Frob.Residual.Retain
