import Subthree.AllBlocks

/-! Combine a dependent family of coordinates into one vector, preserving the exact sum of energies. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {W A J : Type} [Fintype W] [Fintype A] [Fintype J] {μ : Weights W}
  {K : A → Type} [∀ i, Fintype (K i)] {z : ∀ i, W → Vec (K i)} {a b c N L₀ : ℝ}

def gather (z : ∀ i, W → Vec (K i)) (w : W) : Vec (Σ i, K i) :=
  Tensor.vec fun j => z j.1 w j.2 ()

omit [Fintype A] [∀ i, Fintype (K i)] in
lemma gather_centered (hz : ∀ i, Centered μ (z i)) :
    Centered μ (gather z) := by
  unfold Centered meanVec at *
  ext ⟨i,j⟩ k
  cases k
  have h := congrArg (fun v : Vec (K i) => v j ()) (hz i)
  simpa only [Matrix.sum_apply,Matrix.smul_apply,gather,Tensor.vec,Matrix.of_apply,
    Matrix.zero_apply] using h

lemma gather_energy (μ : Weights W) (z : ∀ i, W → Vec (K i)) :
    energy μ (gather z) = ∑ i, energy μ (z i) := by
  simp only [energy,squares,Fintype.sum_sigma,gather,Tensor.vec,Matrix.of_apply]
  exact Coupling.mean_sum univ μ (fun i w => ∑ j, (z i w j ())^2)

lemma gather_budget (hz : ∀ i, energy μ (z i) ≤ a*N) :
    energy μ (gather z) ≤ (Fintype.card A:ℝ)*a*N := by
  rw [gather_energy]
  exact (sum_le_sum (fun i _ => hz i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc])

lemma gather_size (hk : ∀ i, (Fintype.card (K i):ℝ) ≤ a*N^2*L₀^6) :
    (Fintype.card (Σ i, K i):ℝ) ≤ (Fintype.card A:ℝ)*a*N^2*L₀^6 := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  exact (sum_le_sum (fun i _ => hk i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]; ring)

end Slots

end Subthree.Frob
