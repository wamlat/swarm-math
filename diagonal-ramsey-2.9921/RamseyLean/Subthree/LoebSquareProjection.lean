import Subthree.LoebSquareCoords

/-! The same finite approximations give a joint quadratic limit and both exact spectral laws. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Z Q : Bool → Ω → ℝ}

theorem coords_limit {G : ℕ → Bool → Ω → ℝ}
    (h : ∀ j, TendstoInMeasure ν (fun n => G n j) atTop (Q j)) :
    TendstoInMeasure ν (fun n => coords (G n)) atTop (coords Q) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε he
  have hl j := tendstoInMeasure_iff_measureReal_dist.mp (h j) ε he
  have ht := (hl true).add (hl false)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) ht
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω
  change ε ≤ dist (coords (G n) ω) (coords Q ω) at hω
  rw [Prod.dist_eq] at hω
  exact le_max_iff.mp hω

theorem QuadraticApprox.limit (h : QuadraticApprox ν Z Q) (hq : ∀ j, MemLp (Q j) 2 ν) :
    QuadraticLimit ν Z (coords Q) := by
  obtain ⟨D,hd⟩ := h
  refine ⟨fun n => (D n).canonical,?_⟩
  exact coords_limit (G := fun n => (D n).coord)
    fun j => (square_error (fun n => (D n).coord_lp j) (hq j) (hd j)).1

theorem QuadraticApprox.spectrum (h : QuadraticApprox ν Z Q) (j : Bool)
    (hm : Measurable (Z j + Q j)) (hl : MemLp (Z j + Q j) 2 ν)
    (hz : (∫ ω, (Z j + Q j) ω ∂ν) = 0) :
    Nonempty (Marginal.Spectrum (ν.map (Z j + Q j))) := by
  obtain ⟨D,hd⟩ := h
  have ha n := (D n).atoms j
  have hh := square_error (fun n => (Classical.choice (ha n)).lp) hl (by
    simpa only [add_sub_add_left_eq_sub] using hd j)
  exact finite_limit hm hl hz ha hh.1 hh.2

end Subthree.Frob.Loeb
