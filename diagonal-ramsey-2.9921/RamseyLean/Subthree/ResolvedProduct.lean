import Subthree.ResolvedBlock

/-! Use a constant correction on the full block and encode only the large directions on each proper product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

variable {A : Type} [Fintype A] {B : Finset A}

lemma resolved_product (ha : 0 ≤ a) (hn : 0 < N) (hl : 1 ≤ L₀)
    (hb : B.card ≠ 1) (hx : Envelope μ x G) :
    ∃ Q P : Matrix I I ℝ, Correction μ x Q P G a N L₀ ∧
      Resolved μ B (refined μ Q P x) (correction μ Q P x)
        N L₀ (codePrice a G) := by
  have h₀ := zero_lt_one.trans_le hl
  have hd := hx.dev.nonneg 2
  have hc (P : Matrix I I ℝ) (hp : Upper μ x P (N/L₀) (devEnvelope G 2)) :
      Correction μ x 1 P G a N L₀ :=
    ⟨hx,lower_id _ _ _ ha,by rw [project_id]; exact hp⟩
  by_cases he : B = univ
  · refine ⟨1,0,hc _ (upper_zero _ _ hd (div_nonneg hn.le h₀.le)),trim_centered _ _ _,
      fun e => (e he).elim,fun e => (e he).elim,?_⟩
    intro _ i j
    rw [correction_id,adjustment_zero,adjustment_zero]
  obtain ⟨P,hp,hf,hv⟩ := upper_exists hn h₀ hx
  refine ⟨1,P,hc _ hp,trim_centered _ _ _,fun _ => ?_,fun _ => ?_,fun e => (he e).elim⟩
  · rw [refined,project_id]
    exact hv
  · rw [discount,ite_eq_right hb,correction_id]
    exact (adjustment_code hp hf hd hn.le hl).mono (le_max_right _ _) hn.le

end Slots

end Subthree.Frob
