import Subthree.InternalFourth

/-! Finite simultaneous truncation with separate singleton and internal error allowances. -/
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

structure Form (y : Vec (A → I)) (n b ε : ℝ) : Prop where
  size : ‖y‖ ≤ b*n
  op : ∀ S : Finset A, S.Nonempty → Sᶜ.Nonempty → Op (cut S y) b
  gram : ∀ S : Finset A, 2 ≤ S.card → 2 ≤ Sᶜ.card → fourth S y ≤ ε*n

def steps (A : Type) [Fintype A] [DecidableEq A] := (targets A).card

theorem Ready.form (h : Ready x m n H₀ a δ ε) :
    ∃ y, Form y n (cap a (steps A)) (cap a (steps A)*scale (steps A) ε) ∧
      |⟪x-y,m⟫| ≤ scale (steps A) (δ+ε)*(H₀*n) := by
  obtain ⟨z,hz⟩ := h.trim (all_schedule A) rfl
  have ha := h.size.trans_le h.cutoff
  have hb := h.cutoff.trans (cap_ge ha (steps A))
  refine ⟨z,⟨hz.length.trans (mul_le_mul_of_nonneg_right hb h.power.le),
    fun _ hs hc => hz.all_bounds ha hs hc,fun _ hs hc => stage_internal h hz hs hc⟩,hz.loss⟩

lemma Form.relax (h : Form y n b ε) (he : ε ≤ δ) (hn : 0 ≤ n) : Form y n b δ :=
  ⟨h.size,h.op,fun S hs ht => (h.gram S hs ht).trans (mul_le_mul_of_nonneg_right he hn)⟩

end Trim

end Residual

end Subthree.Frob
