import Subthree.QuadraticSlotsTest

/-! The class of tests with squared norm at most a constant times the square of the graph power is stable under composition. -/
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

def Budget (n : ℕ → ℕ) (X : Test I J) :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ‖X.val i‖^2 ≤ b*(n i:ℝ)^2

variable {X : Test I J}

lemma Budget.left (h : Budget n X) (Y : Test J K) : Budget n (X.comp Y) := by
  obtain ⟨b,hb,hx⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [Y.bound,hx] with i hi hq
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((Op.right hi zero_le_one (X.val i)).trans_eq (one_mul _)) 2).trans hq

lemma Budget.thin (h : Budget n X) (hn : Tendsto n U atTop) : Thin n 2 X := by
  obtain ⟨b,hb,hx⟩ := h
  have hs := (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (√b)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hs
  filter_upwards [hx,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have hp' : 0 < (n i:ℝ) := by exact_mod_cast hp
  have hu : ‖X.val i‖ ≤ √b * n i := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hb.le]
  exact (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq
    (show _ = √b/(n i:ℝ) by field_simp)

lemma successive_limits {t M : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ,
    ∀ q : ℝ, 0 < q → |t| ≤ ε*M + q*c) : t = 0 := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply abs_nonpos_iff.mp
  have hm := hi.mul_const M
  rw [zero_mul] at hm
  apply ge_of_tendsto hm
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨c,hc⟩ := h ε he
  have ht := (hi.mul_const c).const_add (ε*M)
  rw [zero_mul,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with q hq using hc q hq

end Retain

end Residual

end Subthree.Frob
