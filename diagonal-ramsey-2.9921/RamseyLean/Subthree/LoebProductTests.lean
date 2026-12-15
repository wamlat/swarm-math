import Subthree.LoebSlabLimit

/-! Joint tests on finite Gaussian blocks bounded by one throughout the interpolation. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable [Fintype J] [Fintype K] {P : J → ExpSum} {R : K → ExpSum}

def boxTest (P : J → ExpSum) (H : J → Ω → ℝ) (ω : Ω) :=
  ∏ i, (P i).eval (H i ω ^ 2)

lemma boxTest_meas (P : J → ExpSum) (hm : ∀ i, Measurable (H i)) :
    Measurable (boxTest P H) := by
  unfold boxTest ExpSum.eval
  fun_prop

omit [MeasurableSpace Ω] in
lemma boxTest_range (hp : ∀ i, (P i).Good) (H : J → Ω → ℝ) (ω : Ω) :
    boxTest P H ω ∈ Set.Icc (0:ℝ) 1 := by
  have hh (i) := (hp i _ (sq_nonneg (H i ω))).1
  exact ⟨prod_nonneg (fun i _ => (hh i).1),
    prod_le_one₀ (fun i _ => (hh i).1) (fun i _ => (hh i).2)⟩

def cuts (a : J → ℝ) (n : ℕ) (i : J) := cutoff (a i) n

omit [MeasurableSpace Ω] in
theorem cutoff_prod (a : J → ℝ) (H : J → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => boxTest (cuts a n) H ω) atTop
      (𝓝 ((slabs H a).indicator (1 : Ω → ℝ) ω)) := by
  have he : (slabs H a).indicator (1 : Ω → ℝ) ω =
      ∏ i, if H i ω ^ 2 ≤ a i then (1:ℝ) else 0 := by
    by_cases hm : ω ∈ slabs H a
    · rw [Set.indicator_of_mem hm]
      exact (prod_eq_one fun i _ => ite_eq_left (hm i)).symm
    rw [Set.indicator_of_notMem hm]
    obtain ⟨i,hi⟩ := not_forall.mp hm
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  rw [he]
  exact tendsto_finsetProd univ fun i _ => cutoff_limit _ (sq_nonneg _)

end Subthree.Frob.Loeb
