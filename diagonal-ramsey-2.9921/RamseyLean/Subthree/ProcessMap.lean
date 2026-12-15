import Subthree.RowProcess

/-! Linear images preserve both centeredness conditions at every stage. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {u : (Fin n → W) → Vec I} {v : (Fin (n+1) → W) → Vec I}
  {h : (Fin n → W) → W → Vec I} {g : W → Vec I}

variable {F : Lists W I}

omit [Fintype J] in
lemma Centered.map (hy : Centered μ y) (A : Matrix J I ℝ) :
    Centered μ (fun i => A*y i) := by
  unfold Centered meanVec at *
  have he := congrArg (fun v : Vec I => A*v) hy
  simpa only [Matrix.mul_zero,Matrix.mul_sum,Matrix.mul_smul] using he

omit [Fintype J] in
lemma Step.map (hs : Step μ u g v h) (A : Matrix J I ℝ) :
    Step μ (fun t => A*u t) (fun i => A*g i) (fun t => A*v t) (fun t i => A*h t i) := by
  refine ⟨?_,hs.single.map A,fun i => (hs.left i).map A,fun t => (hs.right t).map A⟩
  intro t i
  rw [hs.add,Matrix.mul_add,Matrix.mul_add]

omit [Fintype J] in
lemma Process.map (hf : Process μ F g) (A : Matrix J I ℝ) :
    Process μ (fun n t => A*F n t) (fun i => A*g i) := by
  refine ⟨fun t => by rw [hf.start,Matrix.mul_zero],fun n => ?_⟩
  obtain ⟨h,hs⟩ := hf.step n
  exact ⟨_,hs.map A⟩

end Coupling

end Subthree.Frob
