import Subthree.WickVariance

/-! The squared norm of the predicted moment is the pairing count times the corresponding moment of the variance. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

lemma unit_integral (μ : ∀ i, Weights (W i)) (P : Level W) (a : P.Label) :
    P.integral μ (Mask.unit W) a = (P.law μ).mass a := by
  change mean μ (Cells.restrict (P.event a) (Mask.unit W)) = mean μ (Cells.indicator (P.event a))
  simp [Cells.restrict,Cells.indicator,Mask.unit]

theorem predicted_square (A : Type) [Fintype A] [DecidableEq A] (h : HasMoments μ x)
    (hd : Diffuse μ x) (P : Level W) :
    ‖P.predict μ (model (candidate A h)) (Mask.unit W)‖^2 =
      (Fintype.card (Matching A) : ℝ) *
        (P.law μ).avg (fun a d => (variance h P a d)^(Fintype.card A / 2)) := by
  rw [← real_inner_self_eq_norm_sq,← Weights.avg_scale]
  simp only [predict,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    unit_integral,candidate_inner A h hd,Weights.avg]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  simp only [variance,Level.value,mul_assoc,real_inner_comm (average _ (P.event d))]

lemma actual_square (A : Type) [Fintype A] [DecidableEq A] (h : HasMoments μ x) :
    Tendsto (fun i => gramMoment (μ i) (x i) (Fintype.card A)) U
      (𝓝 (‖actual (h.rows A) (Mask.unit W)‖^2)) := by
  apply ((image_norm (mass A h (Mask.unit W))).pow 2).congr'
  apply Eventually.of_forall
  intro i
  change ‖moment (μ i) (rowPower A x i) (fun _ => 1)‖^2 = _
  simp only [moment_square,gramMoment,Weights.avg,kernel,rowPower,tensors,same,word_inner,
    prod_const,card_univ,one_mul]


end Wick

end Subthree.Frob
