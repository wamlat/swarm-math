import Subthree.SampleBias

/-! Both contributions to the bias pair a bounded second moment kernel with the test autocorrelation. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def auto (μ : Weights W) (T : W → V → ℝ) (y z : V) :=
  μ.mean fun x => T x y * T x z

def box (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :=
  ν.avg fun y z => auto μ T y z ^ 2

lemma bias_eq (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    bias μ ν T = ν.avg (auto μ T) := by
  unfold bias
  rw [Weights.avg_rows]
  simp_rw [← mean_square ν]
  rw [Weights.mean_comm μ ν (fun x y => ν.mean (fun z => T x y * T x z))]
  exact congrArg ν.mean (funext fun y => μ.mean_comm ν (fun x z => T x y * T x z))

omit [Fintype L] in
lemma pairing_eq (μ : Weights W) (ν : Weights V) (v : V → L → ℝ) (T : W → V → ℝ) (l : L) :
    pairing μ ν v T l = ν.avg fun y z => v y l * v z l * auto μ T y z := by
  rw [show pairing μ ν v T l = bias μ ν (fun x y => v y l * T x y) from rfl,bias_eq]
  congr 1
  funext y z
  unfold auto
  rw [← Weights.mean_scale]
  exact congrArg μ.mean (funext fun _ => mul_mul_mul_comm _ _ _ _)

lemma pairing_sum (μ : Weights W) (ν : Weights V) (v : V → L → ℝ) (T : W → V → ℝ) :
    (∑ l, pairing μ ν v T l) = ν.avg fun y z => matchesAt v v y z * auto μ T y z := by
  simp only [pairing_eq,Weights.avg_rows,matchesAt,sum_mul,mean_fin]

end Subthree.Labels.Samples
