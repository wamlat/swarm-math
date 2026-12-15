import Subthree.LightUniform

/-! Choose a single threshold for the finitely many singleton cuts before choosing the smaller internal tolerance. -/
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

structure Ranks (n : ℕ → ℕ) (z m : Seq (Tensor.Slots A I)) : Prop where
  singleton : ∀ S ∈ targets A, S.card = 1 → Light n 1 (labels S) m
  internal : ∀ S ∈ targets A, 2 ≤ S.card → Sparse n (labels S) z

lemma Ranks.cutoff (h : Ranks n z m) (hn : Tendsto n U atTop)
    (hd : 0 < δ) (hh : 0 < H₀) :
    ∃ a : ℝ, H₀ ≤ a ∧ ∀ᶠ i in U, ∀ S ∈ targets A, S.card = 1 →
      Small S (m.val i) (H₀*n i/a) δ := by
  have hu (S : Finset A) : ∃ b : ℝ, 0 < b ∧
      ∀ᶠ i in U, S ∈ targets A → S.card = 1 → Small S (m.val i) ((n i:ℝ)/b) δ := by
    by_cases hs : S ∈ targets A ∧ S.card = 1
    · obtain ⟨b,hb,hv⟩ := light_uniform (h.singleton S hs.1 hs.2) hn hd
      exact ⟨b,hb,hv.mono fun _ hi _ _ => by intro _ _ X hx hr; exact hi X hx hr⟩
    exact ⟨1,one_pos,Eventually.of_forall fun _ ht hc => (hs ⟨ht,hc⟩).elim⟩
  choose b hb hv using hu
  obtain ⟨L,hL⟩ := (Set.finite_range b).bddAbove
  let D := max L 1
  have hp : 1 ≤ D := le_max_right _ _
  refine ⟨H₀*D,le_mul_of_one_le_right hh.le hp,?_⟩
  filter_upwards [eventually_all.mpr hv] with i hi S hs hc
  intro _ _ X hx hr
  refine hi S hs hc X hx (hr.trans ?_)
  rw [mul_div_mul_left _ _ hh.ne']
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hb S)
    ((hL (Set.mem_range_self S)).trans (le_max_left _ _))

end Trim

end Residual

end Subthree.Frob
