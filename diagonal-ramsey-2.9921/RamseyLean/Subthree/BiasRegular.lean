import Subthree.BiasSquares

/-! Adding the same Gaussian variable to both sides preserves the mean square error. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}
open Compare
variable {G Q : Bool → Ω → ℝ} {U : Bool → SquareBlock J}
variable [IsProbabilityMeasure ν] {V : ℕ → Bool → SquareBlock J}

lemma approx_lp (hg : Family ν (Sum.elim G H)) (U : Bool → SquareBlock J) (j : Bool) :
    MemLp (approx G H U j) 2 ν := by
  have hs : Family ν ((U j).entries H) := hg.take (fun i => .inr ((U j).s i))
  exact (hg.lp (.inl j)).add (hs.signed_lp _ _)

omit [IsProbabilityMeasure ν] in
lemma approx_meas (hg : Family ν (Sum.elim G H)) (U : Bool → SquareBlock J) :
    Measurable (coords (approx G H U)) := by
  rw [← read_approx]
  exact (read_meas U).comp (block_meas hg.meas _)

theorem approx_tendsto (hg : Family ν (Sum.elim G H)) (hq : ∀ j, MemLp (Q j) 2 ν)
    (ht : ∀ j, Tendsto (fun n => second ν ((V n j).estimate H - Q j)) atTop (𝓝 0)) :
    TendstoInMeasure ν (fun n => coords (approx G H (V n))) atTop (coords (G + Q)) := by
  apply coords_limit (G := fun n => approx G H (V n))
  intro j
  apply (square_error (fun n => approx_lp hg (V n) j) ((hg.lp (.inl j)).add (hq j)) ?_).1
  simpa only [approx,Sum.elim_inl,add_sub_add_left_eq_sub] using ht j

end Subthree.Frob.Loeb.Bias
