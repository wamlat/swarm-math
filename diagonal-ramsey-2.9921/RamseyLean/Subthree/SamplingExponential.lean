import Subthree.SamplingFactor

/-! Iterate the conditional bound over an arbitrary finite set of distinct sampling times. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

theorem difference_exp (ht : ∀ u, Step π₀ ρ D u (τ u))
    (hf : ∀ v, |f v| ≤ B) (t : ℝ) (S : Finset (Fin k)) :
    π₀.mean (fun v => exp (t*differenceSum τ f S v)) ≤ exp (S.card*(t^2*(2*B^2))) := by
  induction S using Finset.induction_on_max with
  | empty => simp [differenceSum,Weights.mean_const]
  | insert u S h ih =>
    have hu : u ∉ S := fun hu => lt_irrefl u (h u hu)
    apply (factor_step ht h hf t).trans
    rw [card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ),
      add_mul,one_mul,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

def spread (τ : Fin k → (Fin k → V) → Weights V) (f : V → ℝ)
    (I : Fin m → Fin k) (v : Fin k → V) :=
  ∑ x, (f (v (I x)) - (τ (I x) v).mean f)

lemma spread_exp (ht : ∀ u, Step π₀ ρ D u (τ u))
    (hf : ∀ v, |f v| ≤ B) (t : ℝ) {I : Fin m → Fin k} (hi : Function.Injective I) :
    π₀.mean (fun v => exp (t*spread τ f I v)) ≤ exp (m*(t^2*(2*B^2))) := by
  have hs := difference_exp ht hf t (univ.image I)
  simpa only [differenceSum,spread,card_image_of_injective _ hi,card_univ,Fintype.card_fin,
    sum_image hi.injOn] using hs


end Sampling

end Subthree
