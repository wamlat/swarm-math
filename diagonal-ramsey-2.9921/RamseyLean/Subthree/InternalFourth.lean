import Subthree.GramReindex

/-! The terminal stage controls the fourth powers of the singular values for every internal split. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

lemma fourth_flip (S : Finset A) (z : Vec (A → I)) :
    fourth Sᶜ z = fourth S z := by
  rw [fourth,cut_opposite,reindex_fourth,Matrix.transpose_transpose,gram_norm]
  rfl

variable (h : Ready x m n H₀ a δ ε) (hz : Stage x m z n H₀ a δ ε (targets A) j)
include h hz

lemma stage_fourth (ht : S ∈ targets A) (hs : 2 ≤ S.card) :
    fourth S z ≤ (cap a j * scale j ε)*n := by
  have ha := h.size.trans_le h.cutoff
  have hb := cap_ge ha j
  rw [mul_assoc]
  exact Small.fourth (hz.small _ ht hs) (ha.trans_le hb) (hz.bound _ ht)
    (hz.length.trans (mul_le_mul_of_nonneg_right (h.cutoff.trans hb) h.power.le))

lemma stage_internal (hs : 2 ≤ S.card) (hc : 2 ≤ Sᶜ.card) :
    fourth S z ≤ (cap a j * scale j ε)*n := by
  rcases le_total S.card Sᶜ.card with hl|hl
  · exact stage_fourth h hz (target_iff.mpr ⟨card_pos.mp (by omega),hl⟩) hs
  rw [← fourth_flip]
  have ht : Sᶜ ∈ targets A := target_iff.mpr ⟨card_pos.mp (by omega),by rwa [compl_compl]⟩
  exact stage_fourth h hz ht hc

end Trim

end Residual

end Subthree.Frob
