import Subthree.ChaosTerm

/-! A graph estimate for any row polynomial of higher coefficient degree with bounded normalized Gaussian covariance. -/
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

abbrev HigherRows (R : Run P) (H : Level R.Row) (i p q : ℕ) :=
  H.Label → R.TrialSpace i → Vec (Shape (R.Row i) (R.quadIndex i × R.quadIndex i) p q)

def higherTerm (h : H.Finer D) (B : R.CellCharts Z j y δ H i) (f : R.HigherRows H i p q) :=
  B.tested f (linBlock h B) (quadBlock h B)

theorem MixedHierarchy.higher_test (k : ℕ) (ds : A → ℕ) (c : ℝ)
    (hd : 2 ≤ p+q) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ f : R.HigherRows (G.levels l) i p q,
        (∀ a, Expansion ds c (f a)) → (∀ a, B.referenceOp a (f a) b) →
        Residual.Retain.Top (R.code j i (higherTerm (G.nested hkl) B f)) ((R.pwr i:ℝ)^2) ε := by
  obtain ⟨d,hd',hu⟩ := G.pairs k p
  obtain ⟨t,ht,hv⟩ := G.pairs k q
  let C := d+t
  have hC : 0 < C := by unfold C; linarith
  have h₁ : d ≤ C^2 := by unfold C; nlinarith
  have h₂ : t ≤ C^2 := by unfold C; nlinarith
  have ha := half_pos (div_pos he hC)
  have hm : Tendsto (fun i => (R.pwr i:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  filter_upwards [second_limit G.moments ds c ha] with l hl
  intro hkl
  filter_upwards [hu,hv,hl,(hm.const_div_atTop b).eventually (gt_mem_nhds ha)]
    with i hi hj hg hv B f hf ho
  have hx : C * (ε/C/2 + b/R.pwr i) ≤ ε := by
    rw [← le_div_iff₀' hC]
    exact (add_le_add le_rfl hv.le).trans_eq (add_halves _)
  intro _ _ X hX hY
  exact (B.tested_top (R.columnWeights j i) f _ _ hd hb hC.le ho (hg B f hf).le
    (fun a => (hi l hkl B a).1.trans h₁) (fun a => (hj l hkl B a).2.trans h₂) X hX hY).trans hx

end Subthree.Run
