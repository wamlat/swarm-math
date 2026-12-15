import Subthree.TensorDifference

/-! Place each term of a finite polynomial into the coefficient of its degree. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

variable {r : V → ℕ} {T : ∀ v : V, W → Matrix J (Fin (r v) → K) ℝ}

def degrees (r : V → ℕ) := univ.image r

def component (r : V → ℕ) (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ)
    (v : V) : Coupling.Coeff W K J :=
  fun n w => if h : r v = n then h ▸ T v w else 0

def collect (r : V → ℕ) (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ) : Coupling.Coeff W K J :=
  fun n w => ∑ v, component r T v n w

lemma mem_degrees (r : V → ℕ) (v : V) : r v ∈ degrees r := mem_image_of_mem _ (mem_univ _)

lemma degree_bound {n m : ℕ} (h : ∀ v, r v ≤ m) (hn : n ∈ degrees r) : n ≤ m := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hn
  exact h v

omit [Fintype W] [Fintype J] in
lemma component_apply (r : V → ℕ) (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ)
    (v : V) (j : W) (z : Vec K) :
    ∑ n ∈ degrees r, component r T v n j * tensorPower n z =
      T v j * tensorPower (r v) z := by
  rw [sum_eq_single_of_mem (r v) (mem_degrees r v)]
  · simp [component]
  · intro n _ hn
    simp [component,Ne.symm hn]

omit [Fintype W] [Fintype J] in
lemma variation_collect (r : V → ℕ) (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ)
    (z : W → Vec K) (i j : W) :
    variation z (collect r T) (degrees r) i j =
      ∑ v, T v j*tensorPower (r v) (z i-z j) := by
  simp only [variation,collect,Matrix.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => component_apply r T v j _

end Slots

end Subthree.Frob
