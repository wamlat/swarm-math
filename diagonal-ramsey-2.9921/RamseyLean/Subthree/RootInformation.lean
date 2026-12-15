import Subthree.EntryScore

/-! The mutual information of the squared-entry coupling is bounded by the spectral entropy of its kernel. -/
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

variable [DecidableEq W] {A : Axes W} {e : W → ℝ}

def information (μ : Weights W) (R : Matrix W W ℝ) := cost (joint R) (independent μ)

def spectralCost (e : W → ℝ) := ∑ i, e i*(-log (e i))

omit [DecidableEq W] in
lemma cost_square (e : W → ℝ) :
    cost e (fun i => (e i)^2) = spectralCost e := by
  unfold cost spectralCost
  apply sum_congr rfl
  intro i _
  rw [Real.log_pow]
  push_cast
  ring

lemma Balanced.spectral_info (h : Balanced μ (A.mat e)) :
    information μ (A.mat e) ≤ spectralCost (fun i => e i^2) := by
  have hc : Compatible (fun i => e i^2) (fun i => (e i^2)^2) :=
    ⟨fun _ => sq_nonneg _,fun _ hi => pow_pos hi _⟩
  have he : ∑ p, joint (A.mat e) p = ∑ i, e i^2 := by
    rw [← A.norm_sq,norm_square,Fintype.sum_prod_type]
    rfl
  rw [← cost_square]
  exact compare_cost h.compatible hc he fun t ht => h.fractions ht


end Coupling

end Subthree.Frob
