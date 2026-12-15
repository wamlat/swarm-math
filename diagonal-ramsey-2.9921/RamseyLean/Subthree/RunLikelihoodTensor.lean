import Subthree.LikelihoodCellMean

/-! Weighted prediction for every contraction of the graph coefficient tensors at fixed degrees. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {d p q : ℕ}

theorem MixedHierarchy.tensor_prediction (k d p q : ℕ) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i, ∀ w f g,
      (∀ a v, |w a v| ≤ 1) →
      (∀ a, B.Models a (linBlock (G.nested hkl) B a) (quadBlock (G.nested hkl) B a)
        d p q b (f a) (g a)) →
      B.loss (R.columnWeights j i) w f g < ε := by
  obtain ⟨c,hc,hu⟩ := G.pairs k p
  obtain ⟨t,ht,hv⟩ := G.pairs k q
  let C := c+t
  have hC : 0 ≤ C := by unfold C; linarith
  have h₁ : c ≤ C^2 := by unfold C; nlinarith
  have h₂ : t ≤ C^2 := by unfold C; nlinarith
  have hm : 0 < b*√C+1 := by positivity
  filter_upwards [mean_deviation G.moments d (div_pos he hm)] with l hl
  intro hkl
  filter_upwards [hu,hv,hl] with i hi hj hg B w f g hw hf
  apply (B.model_bound w hf hC (fun a => (hi l hkl B a).1.trans h₁)
    (fun a => (hj l hkl B a).2.trans h₂)).trans_lt
  apply (mul_le_mul_of_nonneg_left (hg B w hw) (by positivity : 0 ≤ b*√C)).trans_lt
  rw [← mul_div_assoc,div_lt_iff₀ hm]
  linarith only [he]

end Subthree.Run
