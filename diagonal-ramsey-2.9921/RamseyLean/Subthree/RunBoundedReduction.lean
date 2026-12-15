import Subthree.RunBoundedTests

/-! Choose the auxiliary cutoff after the polynomial degree, then the ancestor and cell levels, then the graph index. -/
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

def MixedHierarchy.BoundedTrials (t b : ℝ) (C : ℕ → ℝ) (m : ℕ) (ε : ℝ) :=
  ∃ N : ℝ, 0 ≤ N ∧ ∃ n : ℕ, ∀ L : ℝ, 0 < L →
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      TrialBounds j b C m ε N L (likelihoodTrial (G.nested hkl) B t (n+1))

theorem MixedHierarchy.polynomial_test (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (ha : α ≤ ε)
    (h : G.BoundedTrials t b C m ε) :
    ∀ᶠ i in U, ∃ N : ℝ, ∃ Q : R.RowMap i, ∃ f, PolynomialTest E j t b C m ε N Q f := by
  obtain ⟨N,hN,n,hn⟩ := h
  obtain ⟨D,hD,hd⟩ := G.trial_moment t (n+1) 2
  let L := D / (ε/8)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨k,hk,hk'⟩ := ((hn L hL).and (G.likelihood_cut ht he)).exists
  obtain ⟨l,hkl,hl,hu,hv,hw⟩ := ((eventually_ge_atTop k).and
    (hk.and ((hk' n).and ((hd k).and G.recovery)))).exists
  filter_upwards [hl hkl,hu hkl,hv hkl,hw] with i hi hc hp hq
  have hm : 0 < R.pwr i := by exact_mod_cast R.pwr_pos i
  let B : G.Charts l i := Retain.coordinates _ _ _ hm G.positive
  refine ⟨N,B.proj,_,(hi B).build hN hL ?_ B.isProj ((hq B).trans ha) (hc B)⟩
  rw [← div_eq_inv_mul,div_le_iff₀ hL]
  exact (hp B).trans_eq (mul_div_cancel₀ _ (by positivity : ε/8 ≠ 0)).symm

end Subthree.Run
