import Subthree.GroupedNecessity

/-! Move some row slots into the column index and transport a right contraction by a Kronecker product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

open Localize.Fork (joinInput same_size same_op identity_op)
open Quad (kron kron_op)
variable (e : D ⊕ E ≃ B)

def spread (M : Matrix (B → I) J ℝ) : Matrix (D → I) ((E → I) × J) ℝ :=
  Matrix.of fun i j => M (glue e I (i,j.1)) j.2

lemma spread_norm (M : Matrix (B → I) J ℝ) : ‖spread e M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square,
    ← (glue e I).sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

omit [Fintype I] [Fintype J] [Fintype D] [Fintype B] [Fintype E]
    [DecidableEq D] [DecidableEq B] [DecidableEq E] in
lemma spread_sub (M N : Matrix (B → I) J ℝ) :
    spread e (M-N) = spread e M - spread e N := rfl

omit [Fintype K] [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B] in
lemma spread_mul [DecidableEq I] (M : Matrix (B → I) J ℝ) (X : Matrix J K ℝ) :
    spread e (M*X) = spread e M * kron (1 : Matrix (E → I) (E → I) ℝ) X := by
  ext i ⟨l,k⟩
  rw [spread,Matrix.of_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    sum_eq_single_of_mem l (mem_univ _)]
  · simp [kron,spread]
  intro t _ ht
  simp [kron,Matrix.one_apply_ne ht]

end Grouping

end Residual

end Subthree.Frob
