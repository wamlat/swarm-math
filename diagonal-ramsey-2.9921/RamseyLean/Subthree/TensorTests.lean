import Subthree.LightTransfer

/-! Testing the first two inputs together multiplies their Frobenius budgets and preserves contraction. -/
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

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

abbrev Together (I J : ℕ → Type) (i : ℕ) := I i × J i

def Test.tensor (X : Test I J) (Y : Test K L) : Test (Together I K) (Together J L) :=
  ⟨fun i => kron (X.val i) (Y.val i),by
    filter_upwards [X.bound,Y.bound] with i hx hy
    intro _ _ Z
    simpa only [one_mul] using kron_op hx hy zero_le_one zero_le_one Z⟩

lemma Test.tensor_norm (X : Test I J) (Y : Test K L) (i : ℕ) :
    ‖(X.tensor Y).val i‖ = ‖X.val i‖*‖Y.val i‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact kron_inner _ _ _ _

variable {X : Test I J} {Y : Test K L}

lemma Budget.linear (h : Budget n X) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ‖X.val i‖ ≤ b*n i := by
  obtain ⟨b,hb,hh⟩ := h
  refine ⟨√b,Real.sqrt_pos.mpr hb,?_⟩
  filter_upwards [hh] with i hi
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,Real.sq_sqrt hb.le]

lemma Budget.tensor_thin (h : Budget n X) (hy : Thin n 1 Y) : Thin n 2 (X.tensor Y) := by
  obtain ⟨b,hb,hx⟩ := h.linear
  unfold Thin at hy ⊢
  have ht := hy.const_mul b
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [hx] with i hi
  rw [Test.tensor_norm,pow_one]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    (sq_nonneg _)).trans
  by_cases h₀ : (n i:ℝ) = 0
  · simp [h₀]
  exact le_of_eq (by field_simp)

end Retain

end Residual

end Subthree.Frob
