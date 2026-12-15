import Subthree.FaceGram

/-! A designated source and bounded inputs suffice. Only cuts with monochromatic remaining inputs require a small Gram bound. -/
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

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

structure Rows (μ : Weights W) (X : A → W → Vec I) (p : A)
    (n a c C : ℝ) (F : ℕ → ℝ) : Prop where
  source : Source μ (X p) n c C
  moment : ∀ i, Envelope μ (X i) F
  size : ∀ i, energy μ (X i) ≤ a*n

structure Colored (z : Vec (A → I)) (D : Finset (Rest p)) (n b τ : ℝ) : Prop where
  size : ‖z‖ ≤ b*n
  op : ∀ S : Finset A, S.Nonempty → Sᶜ.Nonempty → Op (cut S z) b
  gram : ∀ S ∈ cuts univ, (Sᶜ ⊆ D ∨ Sᶜ ⊆ Dᶜ) → fourth (promoted S) z ≤ τ*n

lemma Colored.inputs (h : Colored z D₀ n b τ) (hx : Rows μ X p n a c C F)
    (hn : 0 ≤ n) (hb : 0 ≤ b) :
    Inputs μ (face p z) (fun j => X j.val) n (max a b) F := by
  refine ⟨fun j => hx.moment j.val,fun j => (hx.size _).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hn),?_,?_⟩
  · rw [face,flat_norm]
    exact h.size.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  intro S hs _ _ Z
  have ho : Op (cut (promoted S) z) b :=
    h.op _ hs.map ⟨p,mem_compl.mpr (output_out S)⟩
  exact (face_op hb ho Z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def costScale (p : A) (F : ℕ → ℝ) := rawBudget (Rest p) F 2 + 1

lemma costScale_pos (p : A) (F : ℕ → ℝ) : 0 < costScale p F := by
  rw [costScale,rawBudget]
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) one_pos

lemma Colored.mono (h : Colored z D₀ n b τ) (hx : Rows μ X p n a c C F)
    (he : τ = max a b / L₀ / costScale p F) :
    MonoCuts μ (face p z) (fun j => X j.val) D₀ n L₀ (max a b) := by
  intro S hs hm
  apply (face_cost S z hx.moment).trans
  apply (mul_le_mul_of_nonneg_left (h.gram S hs hm) (costScale_pos p F).le).trans
  rw [he,← mul_assoc,mul_div_cancel₀ _ (costScale_pos p F).ne',div_mul_eq_mul_div]

end Trim

end Residual

end Subthree.Frob
