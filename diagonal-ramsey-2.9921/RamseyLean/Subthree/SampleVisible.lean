import Subthree.SampleReadLimit

/-! Fixed finite table approximations at all accuracies give a countable list of row levels which recovers the kernel. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted Tables
variable {p : ℕ → Level W} {n m : ℕ} {M : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

def visible (μ : ∀ i, Weights (W i)) (K : ∀ i, W i → W i → ℝ) :=
  ∃ q : ℕ → Level W, ∀ p : ℕ → Level W, (∀ m, ∀ᶠ n in atTop, q m ≤ p n) →
    ∃ f : Types p → ℝ, Measurable f ∧
      Converges (draws μ) (fun i w => K i w.1 w.2) (fun x => f (project p x))

theorem compact_visible {K : ∀ i, W i → W i → ℝ}
    (hK : Square (draws μ) (fun i w => K i w.1 w.2))
    (hc : Tables.compact μ μ K) : visible μ K := by
  let d (m : ℕ) := (1/2:ℝ)^m
  have hs : Summable d := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose M _ P hP using fun m => hc (d m) (by unfold d; positivity)
  refine ⟨fun m => (P m).left.join (P m).right,?_⟩
  intro p hp
  choose g hg ht using fun m => table_read (P m) (hp m).exists.choose_spec
  let J (m : ℕ) (i : ℕ) (w : Pair W i) := (P m).val i w.1 w.2
  have hJ m : Converges (draws μ) (J m) (fun x => g m (project p x)) :=
    Eventually.of_forall (ht m)
  have he (m : ℕ) : ∀ᶠ i in U, (draws μ i).mean
      (fun w => (K i w.1 w.2 - J m i w)^2) ≤ d m := by
    filter_upwards [hP m] with i hi
    rw [draws,Wick.squared_mean _ (fun x y => (K i x y - J m i (x,y))^2),Weights.avg_rows]
    exact hi.le
  have hl := approx_read hs hK.converges hJ he
  refine ⟨pointLimit g,Measurable.liminf hg,?_⟩
  filter_upwards [hl,hK.converges] with x hx hy
  rw [pointLimit,hx.liminf_eq]
  exact hy

end Subthree.Frob.Loeb
