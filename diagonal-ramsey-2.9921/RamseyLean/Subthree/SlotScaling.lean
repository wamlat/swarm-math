import Subthree.MixedSlotMoments

/-! Move each single-slot estimate to the common order needed for
the mixed moment. All scaling factors are strictly positive. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T}

lemma Growth.scaled {b : ℝ} (hb : Growth μ T b) {d : ℕ} (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ s : ℕ in atTop,
      limit (fun i => gramMoment (μ i) (T i) (2*(s*d))) ≤ ((R * (s:ℝ)^b)^s)^d := by
  obtain ⟨M,hM,hg⟩ := hb
  have ht : Tendsto (fun s => s*d) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_right s hd) tendsto_id
  refine ⟨(M+1)*(d:ℝ)^b,by positivity,?_⟩
  filter_upwards [ht.eventually hg] with s hs
  apply hs.trans
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),← pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith)
    (show 0 ≤ (s:ℝ)^b * (d:ℝ)^b by positivity)).trans_eq (by ring)

omit [DecidableEq A] in
lemma scale_product [Nonempty A] (R b : A → ℝ) (hR : ∀ a, 0 < R a) {s : ℕ} (hs : 0 < s) :
    (∏ a, (R a * (s:ℝ)^(b a))^s) * Fintype.card A ≤
      ((∏ a, R a) * Fintype.card A * (s:ℝ)^(∑ a, b a))^s := by
  rw [prod_pow,prod_mul_distrib,← Real.rpow_sum_of_pos (by positivity),
    mul_right_comm (∏ a, R a) (Fintype.card A : ℝ),mul_pow _ (Fintype.card A : ℝ)]
  have hd : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd hs.ne')
    (pow_nonneg (mul_nonneg (prod_nonneg fun a _ => (hR a).le) (by positivity)) _)

end Tensor
end Subthree.Frob
