import Subthree.RunLinearPolynomial

/-! Second mixed coefficient approximation in squared Frobenius norm. -/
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

theorem MixedHierarchy.linear_near (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      linearLoss (G.nested hkl) B < ε := by
  have hu : 0 < ε/4 := by positivity
  filter_upwards [G.coeff_small hu] with k hk
  obtain ⟨b,hb,hp⟩ := G.pairs k 1
  have hc : 0 < √(2*(b+b)+2) := Real.sqrt_pos.mpr (by linarith)
  have hd := div_pos hu hc
  filter_upwards [hk,G.gram _ (pow_pos hd 2)] with l hl ht
  intro hkl
  filter_upwards [hl hkl,ht,hp] with i hi hg hs B
  have hv := (le_div_iff₀ hc).mp (delta_average (G.levels l) B hd (hg B))
  exact (linearLoss_le _ B (hs l hkl B)).trans_lt (by linarith only [hv,hi B])

end Subthree.Run
