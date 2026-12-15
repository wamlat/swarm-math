import Subthree.SquareSign

/-! Information cost of a deterministic partition and entropy of its output law. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

def info (μ : Weights W) (z : W → W) := μ.mean (fun i => -log (weight μ z i))

lemma info_zero (μ : Weights W) (i : W) : info μ (fun _ => i) = 0 := by
  simp [info,weight,part,μ.total,Weights.mean_const]

lemma info_nn (μ : Weights W) (z : W → W) : 0 ≤ info μ z := by
  simpa only [entropy,Observe.cross,pushed_mean,pushed_weight,info] using entropy_nn (pushed μ z)

variable {E : Type} [Fintype E] [DecidableEq E]

def output (μ : Weights W) (f : W → E) : Weights E where
  mass j := μ.mean fun i => if f i = j then 1 else 0
  nonneg j := μ.mean_nonneg fun i => by split <;> norm_num
  total := by
    rw [← Labels.mean_fin μ univ (fun i j => if f i = j then 1 else 0)]
    simp [Weights.mean_const]

omit [DecidableEq W] in
lemma output_mean (μ : Weights W) (f : W → E) (g : E → ℝ) :
    (output μ f).mean g = μ.mean (fun i => g (f i)) := by
  change (∑ j, (μ.mean fun i => if f i = j then 1 else 0)*g j) = _
  simp only [← Weights.mean_right,← Labels.mean_fin]
  simp

omit [DecidableEq W] in
lemma realizes (μ : Weights W) (f : W → E) (j : E) (hj : 0 < (output μ f).mass j) :
    ∃ i, 0 < μ.mass i ∧ f i = j := by
  by_contra! h
  have hu : (output μ f).mass j ≤ μ.mean (fun _ => 0) := by
    apply μ.mean_except
    intro i hi
    simp [h i hi]
  rw [Weights.mean_const] at hu
  exact hj.not_ge hu


end Partition

end Quad
end Subthree.Frob
