import Subthree.ConditionalVector

/-! The best prediction on a finite observation preserves inner products against every known vector test. -/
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

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q p : W → G}

lemma test_guess (μ : Weights W) (z : W → W) (hp : Known z p) (q : W → G) :
    μ.mean (fun i => ⟪p i,guess μ z q i⟫) = μ.mean (fun i => ⟪p i,q i⟫) := by
  rw [← preserve μ z (fun i => ⟪p i,q i⟫)]
  apply congrArg μ.mean
  funext i
  rw [guess,test_average,Observe.project]
  exact Ent.eq_mean _ fun j hj => by rw [hp j i (Observe.supported μ z i j hj)]

lemma zero_test (μ : Weights W) (z : W → W) (hp : Known z p) (q : W → G) :
    μ.mean (fun i => ⟪p i,noise μ z q i⟫) = 0 := by
  simp only [noise,inner_sub_right,Weights.mean_sub,test_guess μ z hp q,sub_self]

def energy (μ : Weights W) (q : W → G) (z : W → W) := μ.mean (fun i => ‖guess μ z q i‖^2)

lemma gain (μ : Weights W) (q : W → G) (hw : Refines w z) :
    μ.mean (fun i => ‖guess μ w q i - guess μ z q i‖^2) = energy μ q w - energy μ q z := by
  have he : μ.mean (fun i => ⟪guess μ z q i,guess μ w q i⟫) = energy μ q z := by
    rw [test_guess μ w ((known μ z q).finer hw),← test_guess μ z (known μ z q) q]
    simp only [real_inner_self_eq_norm_sq,energy]
  simp only [norm_sub_sq_real,real_inner_comm (guess μ z q _),Weights.mean_sub,Weights.mean_add,
    Weights.mean_scale,he]
  unfold energy
  ring


end Partition

end Quad
end Subthree.Frob
