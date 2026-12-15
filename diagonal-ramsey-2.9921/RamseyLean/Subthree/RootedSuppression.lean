import Subthree.RootedCumulantSum

/-! The growth criterion eliminates the primitive term on every cell of every observation. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

lemma Side.zero_mass (hv : Vanish μ X.X) :
    prim A I (X.mass T) = 0 := by
  obtain ⟨z,hz⟩ := representative (prim A I (X.mass T))
  have hp := prim_member (X.mass T)
  have he := (X.full.zero_iff z).mp (hv z (hz.symm ▸ hp)) (Cells.indicator T)
  change ⟪image z,X.mass T⟫ = 0 at he
  rw [hz,real_inner_comm] at he
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [prim_test _ hp,he]

lemma Side.zero_core (hv : Vanish μ X.X) (a : P.Label) : X.core P a = 0 := by
  change prim A I ((prob μ (P.event a))⁻¹ • X.mass (P.event a)) = 0
  rw [map_smul,X.zero_mass _ hv,smul_zero]

theorem cumulant_zero [Nonempty A] {b : A → ℝ}
    (hg : ∀ a, Growth μ (component X.X a) (b a))
    (hb : ∑ a, b a < 2 * ((Fintype.card A:ℝ) - 1)) (u v : P.Label) :
    cumulantCell X Y P u v = 0 := by
  rw [cumulantCell,X.zero_core P (slot_suppression X.moments hg hb),inner_zero_left]

theorem three_gaussians {G : Finset A} (hc : 3 ≤ G.card)
    (hg : ∀ a, Growth μ (component X.X a) (if a ∈ G then 1 else 2)) (u v : P.Label) :
    cumulantCell X Y P u v = 0 := by
  have hn : Nonempty A := (Finset.card_pos.mp (show 0 < G.card by omega)).to_subtype
    |>.map Subtype.val
  apply cumulant_zero X Y P hg _ u v
  have he : (∑ a : A, if a ∈ G then (1:ℝ) else 2) =
      2 * (Fintype.card A:ℝ) - G.card := by
    have hh (a : A) : (if a ∈ G then (1:ℝ) else 2) = 2 - if a ∈ G then 1 else 0 := by
      split <;> norm_num
    rw [sum_congr rfl (fun i _ => hh i),sum_sub_distrib,sum_const,sum_boole]
    simp [mul_comm]
  rw [he]
  have ht : (3:ℝ) ≤ G.card := by exact_mod_cast hc
  linarith

end Subthree.Frob.Tensor.Rooted
