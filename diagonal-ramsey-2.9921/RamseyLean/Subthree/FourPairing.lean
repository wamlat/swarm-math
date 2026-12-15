import Subthree.TripleEstimate

/-! Isolate one input, apply the doubled estimate retaining the source, then use the energy of the isolated input. -/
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

theorem four_estimate (p : A) (ha : Fintype.card A = 4)
    (a c C : ℝ) (F : ℕ → ℝ) (hb : 0 < b) (hd : 0 < δ) :
    ∃ τ N₀ : ℝ, 0 < τ ∧ 0 < N₀ ∧ ∀ n : ℝ, N₀ ≤ n →
      ∀ {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
        {μ : Weights W} {X : A → W → Vec I} {z : Vec (A → I)},
      Rows μ X p n a c C F → Form z n b τ → |⟪z,averageWord μ X⟫| ≤ δ*n := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Rest p) by have := rest_count p; omega)
  have hk : Fintype.card (Rest u.val) = 3 := by have := rest_count u.val; omega
  let d := max a 1
  have hu : 0 < d := one_pos.trans_le (le_max_right _ _)
  obtain ⟨τ,N₀,ht,hN,h⟩ := triple_estimate (⟨p,u.property.symm⟩ : Rest u.val)
    hk a c C F hb (show 0 < δ^2/d by positivity)
  refine ⟨τ,N₀,ht,hN,?_⟩
  intro n hn W I _ _ _ μ X z hx hz
  have hN' := hN.trans_le hn
  have hs := h n hn (hx.restrict u.property.symm) (hz.triple u.val ha hb.le)
  have he : energy μ (X u.val) ≤ d*n :=
    (hx.size _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN'.le)
  rw [face_signal u.val]
  apply le_of_sq_le_sq _ (mul_pos hd hN').le
  rw [sq_abs,rowSignal]
  refine (Localize.mean_cs μ _ _).trans ((mul_le_mul he hs
    (μ.mean_nonneg fun _ => sq_nonneg _) (mul_pos hu hN').le).trans_eq ?_)
  field_simp

end Trim

end Residual

end Subthree.Frob
