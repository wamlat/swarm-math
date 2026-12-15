import Subthree.CellLevelTest

/-! Covariance energy increases by the exact mean squared displacement under refinement. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

def energy (P : Level W) (h : HasMoments μ x) :=
  (P.law μ).mean fun a => ‖P.value h a‖^2

lemma energy_nn (P : Level W) (h : HasMoments μ x) : 0 ≤ P.energy h :=
  (P.law μ).mean_nonneg fun _ => sq_nonneg _

lemma energy_le (P : Level W) {h : HasMoments μ x} (hu : Uniform h M) :
    P.energy h ≤ M^2 :=
  (P.law μ).mean_le fun a => pow_le_pow_left₀ (norm_nonneg _) (hu (P.event a)) _

theorem gain (h : HasMoments μ x) {t : Q.Label → P.Label}
    (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    (Q.law μ).mean (fun b => ‖P.value h (t b) - Q.value h b‖^2) =
      Q.energy h - P.energy h := by
  have hl := lift_test h ht (P.value h)
  simp only [real_inner_self_eq_norm_sq] at hl
  simp only [norm_sub_sq_real,Weights.mean_sub,Weights.mean_add,Weights.mean_scale,hl,
    lift_mean μ ht (fun a => ‖P.value h a‖^2),energy]
  ring

lemma Finer.mono (hr : Q.Finer P) (h : HasMoments μ x) :
    P.energy h ≤ Q.energy h := by
  obtain ⟨t,ht⟩ := hr
  rw [← sub_nonneg,← gain h ht]
  exact (Q.law μ).mean_nonneg fun _ => sq_nonneg _


end Level

end Cells

end Subthree.Frob
