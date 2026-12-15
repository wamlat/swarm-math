import Subthree.ProcessEnergy

/-! Bounds for finite sums of random matrices over arbitrary finite index sets. -/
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

variable {A : Type} {D : Finset A}

lemma mean_sum (D : Finset A) (μ : Weights W) (X : A → W → ℝ) :
    μ.mean (fun w => ∑ i ∈ D, X i w) = ∑ i ∈ D, μ.mean (X i) := by
  simp only [Weights.mean,mul_sum]
  rw [sum_comm]

lemma Centered.sum {X : A → W → Vec I} (hx : ∀ i ∈ D, Centered μ (X i)) :
    Centered μ (fun w => ∑ i ∈ D, X i w) := by
  rw [centered_iff]
  intro z
  simp only [inner_sum,mean_sum]
  exact sum_eq_zero fun i hi => (hx i hi).pair z

lemma sq_norm_sum (D : Finset A) (f : A → Matrix I J ℝ) :
    ‖∑ i ∈ D, f i‖^2 ≤ D.card * ∑ i ∈ D, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le D f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

lemma sum_energies (D : Finset A) (μ : Weights W) (X : A → W → Matrix I J ℝ) :
    μ.mean (fun w => ‖∑ i ∈ D, X i w‖^2) ≤
      D.card * ∑ i ∈ D, μ.mean (fun w => ‖X i w‖^2) := by
  apply (μ.mean_mono fun w => sq_norm_sum D (fun i => X i w)).trans_eq
  rw [Weights.mean_scale]
  simp only [mean_sum]

end Coupling

end Subthree.Frob
