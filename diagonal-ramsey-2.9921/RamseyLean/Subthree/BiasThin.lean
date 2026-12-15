import Subthree.BiasImageLaw

/-! Label each variable according to whether it is a count or a Gaussian entry. Every cumulant with three Gaussian slots must vanish. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}

structure Thin (ν : Measure Ω) (H : J → Ω → ℝ) (σ : J → Bool) : Prop extends MomentLaw ν H where
  higher : ∀ {A : Type} [Fintype A] [DecidableEq A] (s : A → J),
    3 ≤ mult (σ ∘ s) false → cumulant ν H s = 0

def Respects (σ : J → Bool) (c : Bool → B → ℝ) (j : B → J) :=
  ∀ l i, c l i ≠ 0 → σ (j i) = l

omit [DecidableEq A] [Fintype B] in
lemma Respects.same (hc : Respects σ c j) (s : A → Bool) (v : A → B)
    (hv : coeffs c s v ≠ 0) : σ ∘ (j ∘ v) = s := by
  funext a
  apply hc (s a) (v a)
  exact fun h => hv (prod_eq_zero (mem_univ a) h)

theorem Thin.combine (h : Thin ν H σ) (hc : Respects σ c j) :
    Thin ν (Bias.combine c j H) id where
  toMomentLaw := combine_law c j h.toMomentLaw
  higher s hs := by
    rw [combine_cumulant c j h.toMomentLaw,imageCum]
    apply sum_eq_zero
    intro v _
    by_cases hv : coeffs c s v = 0
    · rw [hv,zero_mul]
    rw [h.higher (j ∘ v) (by rw [hc.same s v hv]; exact hs),mul_zero]

end Subthree.Frob.Loeb.Bias
