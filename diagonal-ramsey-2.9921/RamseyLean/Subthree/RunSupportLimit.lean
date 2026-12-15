import Subthree.RunSupportMean

/-! All fixed affine scores obey the Gaussian support inequalities in mean in the successive hierarchy limits. -/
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
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}

theorem MixedHierarchy.gap_mean (ha : R.AffineScore f x) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      sampleMean (G.nested hkl) B (fun X => X.gap (R.limitingDen j) f x) < ε := by
  obtain ⟨hf,r,hr,hx⟩ := ha
  have hs : Poly (squareScore f) := hf.pow 2
  obtain ⟨K,hk,hj⟩ := normal_bound R hs
  have hd := inv_pos.mpr (R.limitingDen_pos j)
  let c := r + 1 + (R.limitingDen j)⁻¹ + (1+K+1)
  have hc : 0 < c := by unfold c; positivity
  let δ := ε/2/c
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : r*δ + δ + (R.limitingDen j)⁻¹ * δ + δ*(1+K+1) < ε := by
    have h₂ : δ*c = ε/2 := div_mul_cancel₀ _ hc.ne'
    unfold c at h₂
    linarith
  filter_upwards [G.response_near (pow_pos hδ 2)] with k ht
  filter_upwards [ht,G.scalar_transfer k hf hδ,G.positive_transfer k hf hδ,
    G.scalar_transfer k hs zero_lt_one] with l hl hu hv hw
  intro hkl
  filter_upwards [hl hkl,hu hkl,hv hkl,hw hkl,R.edge_normalization j hδ] with i hi ha hb hc' hy B
  apply (support_mean _ B hδ.le hk hr hy (hi B).le (hj _ B) (hx _ B)).trans_lt
  apply lt_of_le_of_lt _ h₁
  apply add_le_add
  · exact add_le_add (add_le_add le_rfl (ha B (fun _ _ => 1) (by simp)).le)
      (mul_le_mul_of_nonneg_left (hb B (fun _ _ => 1) (by simp)).le hd.le)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc' B (fun _ _ => 1) (by simp)).le) hδ.le

end Subthree.Run
