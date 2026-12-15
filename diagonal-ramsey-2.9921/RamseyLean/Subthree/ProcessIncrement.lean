import Subthree.SumEnergies

/-! Centered interactions from different splits may be summed without any independence between splits. -/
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

lemma Increment.of_sum (H : A → (Fin n → W) → W → Vec I)
    (ha : ∀ t i, F (n+1) (Observe.cons i t) = F n t+g i+∑ j ∈ D, H j t i)
    (hg : Centered μ g)
    (hl : ∀ j ∈ D, ∀ i, Centered (draws n μ) (fun t => H j t i))
    (hr : ∀ j ∈ D, ∀ t, Centered μ (H j t))
    (hb : ∀ j ∈ D, (draws n μ).mean (fun t => energy μ (H j t)) ≤ c) :
    Increment μ F g n (D.card^2*c) := by
  refine ⟨fun t i => ∑ j ∈ D, H j t i,⟨ha,hg,?_,?_⟩,?_⟩
  · exact fun i => Centered.sum (X := fun j t => H j t i) (fun j hj => hl j hj i)
  · exact fun t => Centered.sum (X := fun j => H j t) (fun j hj => hr j hj t)
  · apply ((draws n μ).mean_mono (fun t => sum_energies D μ (fun j => H j t))).trans
    rw [Weights.mean_scale,sq,mul_assoc]
    simp only [mean_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [nsmul_eq_mul,energy] using
      sum_le_card_nsmul D (fun j => (draws n μ).mean (fun t => energy μ (H j t))) c hb

end Coupling

end Subthree.Frob
