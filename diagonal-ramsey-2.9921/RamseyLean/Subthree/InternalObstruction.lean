import Subthree.MaskedMomentRows

/-! A nonzero primitive remainder must violate at least one internal rank bound. The singleton estimates are automatic for the weighted moment. -/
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
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping
variable [∀ i, Nonempty (I i)] (h : Regime μ x n d b a c)
  (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

omit [∀ i, Nonempty (I i)] in
lemma Decomp.norm_pair (hz : Decomp h z f) (ha : 3 ≤ Fintype.card A) :
    ⟪image z,image (mass A h.moments f)⟫ = ⟪image z,image z⟫ := by
  have he := (Submodule.mem_orthogonal' _ _).mp (hz.prim.perp_pairs h.moments ha) _ hz.rest
  rw [inner_sub_right] at he
  exact sub_eq_zero.mp he

lemma Decomp.internal_obstruction (hz : Decomp h z f) (ha : 4 ≤ Fintype.card A)
    (hn : image z ≠ 0) :
    ∃ S : Finset A, S ∈ Trim.targets A ∧ 2 ≤ S.card ∧ ¬ Sparse n (Trim.labels S) z := by
  by_contra he
  apply hn
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← Decomp.norm_pair h z f hz (by omega)]
  refine mass_pairing h z f ha ⟨?_,?_⟩
  · intro S _ hs J _ X hx
    exact h.singletons (Trim.labels S) f (Or.inl (by rwa [Fintype.card_coe])) X hx
  intro S hs hc J _ X hx
  have hh : Sparse n (Trim.labels S) z := by
    by_contra hv
    exact he ⟨S,hs,hc,hv⟩
  exact hh X hx

end Retain

end Residual

end Subthree.Frob
