import Subthree.LikelihoodPositive

/-! Uniform polynomial majorants for integrable tests with polynomial error bounds. -/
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

theorem Approaches.majorant (hf : Approaches L f) (hL : 0 ≤ L)
    (hi : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (v : Vec J) (T : Matrix I I ℝ),
      ‖v‖ ≤ L → ‖T‖ ≤ L → Tᵀ = T → Integrable (standardTest f v T) (stdLaw (I ⊕ J)))
    (he : 0 < ε) :
    ∃ g, Poly g ∧ (∀ s τ u, parameters s τ ∈ boxSet L → f s τ u ≤ g s τ u) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (v : Vec J) (T : Matrix I I ℝ),
        ‖v‖ ≤ L → ‖T‖ ≤ L → Tᵀ = T →
        (∫ w, standardTest g v T w ∂stdLaw (I ⊕ J)) ≤
          (∫ w, standardTest f v T w ∂stdLaw (I ⊕ J)) + ε := by
  obtain ⟨p,e,hp,hb,h⟩ := hf _ (half_pos he)
  have hg := hp.add hb.1
  refine ⟨_,hg,?_,?_⟩
  · intro s τ u hs
    exact sub_le_iff_le_add'.mp (abs_le.mp (h s τ u hs)).2
  intro I J _ _ _ v T hv ht hs
  have hx := hi v T hv ht hs
  have hu := hb.2 v T hv ht hs
  have hy := hu.scale (by norm_num : (0:ℝ) ≤ 2)
  have hz := hg.standard_integrable hL hv ht hs
  apply (integral_mono hz (hx.add hy.1) ?_).trans
  · simp only [Pi.add_apply,integral_add hx hy.1]
    exact add_le_add le_rfl (hy.2.trans_eq (by ring))
  intro w
  simp only [Pi.add_apply,standardTest]
  linarith only [(abs_le.mp (h _ _ (reading v T w) (in_box hv ht))).1]

end Chaos

end Subthree.Frob.Residual.Retain
