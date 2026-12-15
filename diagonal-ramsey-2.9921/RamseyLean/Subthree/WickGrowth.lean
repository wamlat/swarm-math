import Subthree.WickEven

/-! The scalar moment formula gives square-root growth of the limiting Gram norms. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

lemma moment_bound (s : ℕ) (hd : Diffuse μ x) (hp : Gaussian h p)
    (hu : Uniform (h.rows Bool) M) :
    gramLimit μ x (2*s) ≤ (M^2 * (s:ℝ))^s := by
  apply le_of_tendsto' (even_limit s hd hp)
  intro l
  have hv := ((p l).law μ).avg_mono (fun a d =>
    pow_le_pow_left₀ (variance_nonneg h (p l) a d)
      (variance_le (h := h) hu (p l) a d) s)
  rw [Weights.avg_const] at hv
  rw [mul_pow,mul_comm ((M^2)^s)]
  have hn : (coeff s : ℝ) ≤ (s:ℝ)^s := by exact_mod_cast coeff_le s
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hn (by positivity))

theorem growth (hd : Diffuse μ x) (hp : Gaussian h p)
    (hu : Uniform (h.rows Bool) M) : Growth μ x 1 := by
  refine ⟨M^2,sq_nonneg _,Eventually.of_forall fun s => ?_⟩
  rw [Real.rpow_one]
  exact moment_bound s hd hp hu


end Wick

end Subthree.Frob
