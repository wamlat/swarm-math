import Subthree.RootInformation

/-! Countable column expansions are preserved by every finite linear map. -/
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

variable {Ω : Type} {H : Ω → W → ℝ} {e κ : W → ℝ} {γ : Ω → ℝ}

def Expansion (M : Matrix W W ℝ) (H : Ω → W → ℝ) :=
  ∀ i j, HasSum (fun o => H o i*H o j) (M i j)

def mapped (T : Matrix V W ℝ) (H : Ω → W → ℝ) (o : Ω) (i : V) :=
  ∑ j, T i j*H o j

omit [Fintype V] in
lemma Expansion.map (h : Expansion M H) (T : Matrix V W ℝ) :
    Expansion (T*M*Tᵀ) (mapped T H) := by
  intro i j
  have hh : HasSum (fun o => ∑ b, ∑ a, T i a*(H o a*H o b)*T j b)
      (∑ b, ∑ a, T i a*M a b*T j b) :=
    hasSum_sum fun b _ => hasSum_sum fun a _ => ((h a b).mul_left _).mul_right _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  convert hh using 1
  funext o
  rw [mapped,mapped,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  exact sum_congr rfl fun a _ => by ring

omit [Fintype W] in
lemma Expansion.square (h : Expansion M H) (i : W) :
    HasSum (fun o => H o i^2) (M i i) := by
  simpa only [sq] using h i i

omit [Fintype W] in
lemma Expansion.entry (h : Expansion M H) (o : Ω) (i : W) :
    H o i^2 ≤ M i i := by
  exact ((h.square i).summable.le_tsum o (fun _ _ => sq_nonneg _)).trans_eq
    (h.square i).tsum_eq


end Coupling

end Subthree.Frob
