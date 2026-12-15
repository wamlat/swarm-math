import Subthree.MixedRate

/-! Prediction on a pair of cells is the product of the conditional
lists. Refining one observation contracts the mixed residual energy. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

lemma swap_energy (μ : Weights W) (ν : Weights V) (f : W → L → ℝ) (g : V → L → ℝ) :
    entryEnergy μ ν f g = entryEnergy ν μ g f := by
  rw [entryEnergy,entryEnergy,μ.mean_comm ν (fun i j => matchesAt f g i j ^ 2)]
  simp only [match_symm f g]

lemma sq_mean (μ : Weights W) (u : W → ℝ) :
    μ.mean u ^ 2 ≤ μ.mean (fun i => u i ^ 2) := by
  simpa only [mul_one,one_pow,Weights.mean_const] using Variation.cs μ u (fun _ => 1)

variable [DecidableEq W] [DecidableEq V]
  {r z z' : W → W} {s w w' : V → V}

omit [Fintype V] [DecidableEq V] in
lemma project_count (μ : Weights W) (z : W → W) (f : W → L → ℝ) (g : V → L → ℝ) (i : W) (j : V) :
    matchesAt (estimates μ z f) g i j = project μ z (fun v => matchesAt f g v j) i := by
  simp only [matchesAt,estimates,project,mean_fin,Weights.mean_right]

theorem prediction (μ : Weights W) (ν : Weights V) (z : W → W) (w : V → V)
    (f : W → L → ℝ) (g : V → L → ℝ) (i : W) (j : V) :
    matchesAt (estimates μ z f) (estimates ν w g) i j =
      (law μ z i).mean fun v => (law ν w j).mean (matchesAt f g v) := by
  rw [project_count]
  apply congrArg (law μ z i).mean
  funext v
  rw [match_symm,project_count]
  simp only [project,match_symm g f]

omit [DecidableEq V] in
lemma contract (μ : Weights W) (ν : Weights V) (z : W → W) (f : W → L → ℝ) (g : V → L → ℝ) :
    entryEnergy μ ν (estimates μ z f) g ≤ entryEnergy μ ν f g := by
  rw [entryEnergy,entryEnergy,
    μ.mean_comm ν (fun i j => matchesAt (estimates μ z f) g i j ^ 2),
    μ.mean_comm ν (fun i j => matchesAt f g i j ^ 2)]
  apply ν.mean_mono
  intro j
  simp_rw [project_count]
  apply (μ.mean_mono fun i => sq_mean (law μ z i) (fun v => matchesAt f g v j)).trans
  exact (preserve μ z (fun i => matchesAt f g i j ^ 2)).le

def increment (μ : Weights W) (z z' : W → W) (f : W → L → ℝ) (i : W) (l : L) :=
  estimates μ z' f i l - estimates μ z f i l

omit [Fintype L] in
lemma increment_eq (μ : Weights W) (hz : Refines z' z) (f : W → L → ℝ) :
    increment μ z z' f = estimates μ z' (residual μ z f) := by
  funext i l
  have he := congrFun (((project_known μ z (fun j => f j l)).finer hz).fixed μ) i
  change estimates μ z' f i l - estimates μ z f i l =
    (law μ z' i).mean (fun j => f j l - estimates μ z f j l)
  rw [Weights.mean_sub]
  exact congrArg (fun v => estimates μ z' f i l - v) he.symm

omit [DecidableEq V] in
theorem increment_energy (μ : Weights W) (ν : Weights V) (hz : Refines z' z)
    (f : W → L → ℝ) (g : V → L → ℝ) :
    entryEnergy μ ν (increment μ z z' f) g ≤ entryEnergy μ ν (residual μ z f) g := by
  rw [increment_eq μ hz]
  exact contract _ _ _ _ _

end Mixed
end Subthree
