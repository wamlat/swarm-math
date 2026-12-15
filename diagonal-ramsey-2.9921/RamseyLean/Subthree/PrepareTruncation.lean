import Subthree.MomentRanks

/-! Pass from the rank hypotheses in the limiting space to the finite simultaneous truncation on a large set of indices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Trim
open Retain Slots
open scoped Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable [∀ i, Nonempty (I i)] {S T : Finset A} {z y m : Seq (Tensor.Slots A I)}
  {H₀ ξ τ : ℝ}

lemma Ranks.prepare (h : Ranks n z m) (hn : Tendsto n U atTop)
    (hd : 0 < δ) (hh : 0 < H₀) (hu : ∀ᶠ i in U, ‖z.val i‖ ≤ H₀ ∧ ‖m.val i‖ ≤ H₀) :
    ∃ a : ℝ, H₀ ≤ a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U,
      Ready ((n i:ℝ) • z.val i) (m.val i) (n i) H₀ a δ ε := by
  obtain ⟨a,ha,hs⟩ := h.cutoff hn hd hh
  refine ⟨a,ha,?_⟩
  intro ε he
  have ht : ∀ᶠ i in U, ∀ S ∈ targets A, 2 ≤ S.card →
      Small S (z.val i) (n i) ε := by
    apply eventually_all.mpr
    intro S
    by_cases hc : S ∈ targets A ∧ 2 ≤ S.card
    · exact (sparse_uniform (h.internal S hc.1 hc.2) he).mono
        fun _ hi _ _ => by intro _ _ X hx hr; exact hi X hx hr
    exact Eventually.of_forall fun _ hh hu => (hc ⟨hh,hu⟩).elim
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hu,hs,ht] with i hp hi h₁ h₂
  refine ⟨by exact_mod_cast hp,hh,ha,hd.le,he.le,?_,hi.2,h₁,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_comm H₀]
    exact mul_le_mul_of_nonneg_left hi.1 (Nat.cast_nonneg _)
  intro S hc hl _ _ X hx hr
  exact Small.scale (h₂ S hc hl) (Nat.cast_nonneg _) X hx hr

omit [∀ i, Nonempty (I i)] in
lemma common_size (z m : Seq (Tensor.Slots A I)) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ i in U, ‖z.val i‖ ≤ H ∧ ‖m.val i‖ ≤ H := by
  obtain ⟨a,ha⟩ := z.controlled.bound
  obtain ⟨b,hb⟩ := m.controlled.bound
  refine ⟨max 1 (max a b),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ha,hb] with i hi hj
  exact ⟨hi.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hj.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Trim

end Residual

end Subthree.Frob
