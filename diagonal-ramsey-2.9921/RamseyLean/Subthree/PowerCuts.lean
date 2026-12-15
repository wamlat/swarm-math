import Subthree.TestedRecovery
import Subthree.MatchedThreshold

/-! Cut at a constant multiple of the reciprocal power. Both projections meet the test budget. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable (g : B ⊕ C ≃ A) (z y : Seq (Slots A I))

theorem power_cuts (hn : Tendsto n U atTop) (ha : 0 < a) :
    ∃ (P : Test (Arr C I) (Arr C I)) (Q : Test (Arr B I) (Arr B I)),
      Match g z P Q ∧ Budget n P ∧ Budget n Q ∧
      ∀ᶠ i in U, Op (mat g z i - mat g z i * P.val i) (a/n i) := by
  classical
  let t := fun i => if 0 < n i then a/(n i:ℝ) else 1
  have ht (i : ℕ) : 0 < t i := by
    unfold t
    split <;> positivity
  choose P Q hp hq he hP hQ hr using fun i => matched_threshold (mat g z i) (ht i)
  let P' : Test (Arr C I) (Arr C I) := ⟨P,Eventually.of_forall fun i => (hp i).bound⟩
  let Q' : Test (Arr B I) (Arr B I) := ⟨Q,Eventually.of_forall fun i => (hq i).bound⟩
  obtain ⟨M,hM⟩ := z.controlled.bound
  have hu : ∀ᶠ i in U, ∀ r : ℝ, t i ^ 2*r ≤ ‖mat g z i‖^2 →
      r ≤ ((M^2+1)/a^2)*(n i:ℝ)^2 := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hM] with i hi hm r h
    have hn' : 0 < (n i:ℝ) := by exact_mod_cast hi
    rw [mat_norm] at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (ht i))
    apply (h.trans (pow_le_pow_left₀ (norm_nonneg _) hm 2)).trans
    apply (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)).trans_eq
    rw [show t i = a/n i from ite_eq_left hi]
    field_simp
  refine ⟨P',Q',⟨hp,he⟩,⟨_,by positivity,hu.mono fun i h => h _ (hP i)⟩,
    ⟨_,by positivity,hu.mono fun i h => h _ (hQ i)⟩,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  intro _ _ Z
  simpa only [t,ite_eq_left hi] using hr i Z

end Retain

end Residual

end Subthree.Frob
