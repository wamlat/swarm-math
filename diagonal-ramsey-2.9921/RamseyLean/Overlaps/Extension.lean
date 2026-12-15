module

public import Overlaps.Gain
public import Overlaps.Averages

/-! The final red-or-blue averaging argument of the short manuscript. -/

@[expose] public section
noncomputable section
namespace Overlaps
namespace Weights
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Weights ι)
  (red : ι → ι → Prop) [DecidableRel red]

/-- The red and blue gains are restricted to their respective open neighbourhoods. -/
def redSum (R : ι → ι → ℝ) (v : ι) :=
  μ.mean (fun i => if i ≠ v ∧ red i v then R i v else 0)

def blueSum (B : ι → ι → ℝ) (v : ι) :=
  μ.mean (fun i => if i ≠ v ∧ ¬red i v then B i v else 0)

lemma minimum_le (R B : ι → ι → ℝ) (v : ι) :
    μ.mean (fun i => if i ≠ v then min (R i v) (B i v) else 0) ≤
      μ.redSum red R v + μ.blueSum red B v := by
  rw [redSum, blueSum, ← μ.mean_add]
  apply μ.mean_mono
  intro i
  by_cases hi : i = v
  · simp [hi]
  by_cases hr : red i v
  · simp [hi, hr]
  · simp [hi, hr]

lemma extension_of_average (R B : ι → ι → ℝ) (T : ι → Prop) [DecidablePred T]
    {α η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hα : 1 - η/3 ≤ α)
    (havg : 1 - η/3 ≤ μ.avg (fun i v => if T v ∧ i ≠ v then min (R i v) (B i v) else 0)) :
    ∃ v, T v ∧ 1-η < α * (μ.redSum red R v + μ.blueSum red B v) := by
  have ha : 0 ≤ α := by linarith
  by_contra! h
  rw [μ.avg_columns] at havg
  have hu : α * μ.mean (fun v => μ.mean
      (fun i => if T v ∧ i ≠ v then min (R i v) (B i v) else 0)) ≤ 1-η := by
    rw [← μ.mean_scale]
    apply μ.mean_le
    intro v
    by_cases hv : T v
    · simp only [hv, true_and]
      exact (mul_le_mul_of_nonneg_left (μ.minimum_le red R B v) ha).trans (h v hv)
    · simp only [hv, false_and, ↓reduceIte, μ.mean_const, mul_zero]
      linarith
  have lo : (1-η/3) * (1-η/3) ≤ 1-η :=
    (mul_le_mul hα havg (by linarith) ha).trans hu
  linarith only [lo, hη, sq_nonneg η]

end Weights

/-- For every fixed positive gap, maximality cannot give both extension
bounds for every typical vertex. No symmetry of the colouring is required. -/
theorem extension_exists (q : Profile) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ m ≥ N, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (μ : Weights ι) (X Y d e : ι → ι → ℝ)
      (red : ι → ι → Prop) [DecidableRel red] (T : ι → Prop) [DecidablePred T] (α : ℝ),
      Gram X → Gram Y → (∀ i j, Y i j ∈ q.second) →
      (∀ i j, |d i j-1| ≤ κ) → (∀ i j, |e i j-1| ≤ κ) →
      μ.avg (fun i j => D m (d i j*X i j) + D m (e i j*Y i j)) ≤ C →
      (∀ i, μ.mass i ≤ κ) → μ.mean (fun v => if T v then 0 else 1) ≤ κ →
      1 - κ ≤ α →
      ∃ v, T v ∧ 1 - η < α * (
        μ.redSum red (fun i j => q.red m (d i j*X i j) (e i j*Y i j)) v +
        μ.blueSum red (fun i j => q.blue m (d i j*X i j) (e i j*Y i j)) v) := by
  obtain ⟨N, k, hk, H⟩ := perturbed_gain q hC (show 0 < η/3 by positivity)
  refine ⟨N, min (k/2) (η/3), lt_min (by positivity) (by positivity), ?_⟩
  intro m hm ι inst eq μ X Y d e red dec T decT α hx hy hy' hd he hc hatom ht hα
  have hsmall : min (k/2) (η/3) ≤ k := (min_le_left _ _).trans (by linarith)
  have hmass := μ.exceptional_mass T (k := k)
    (fun i => (hatom i).trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  have hgain := H m hm μ X Y d e (fun i j => T j ∧ i ≠ j) hx hy hy'
    (fun i j => (hd i j).trans hsmall) (fun i j => (he i j).trans hsmall) hc hmass
  apply μ.extension_of_average red _ _ T hη hη' _ hgain
  linarith only [hα, min_le_right (k/2) (η/3)]

end Overlaps
