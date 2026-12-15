import Subthree.SectionThreshold

/-! The amplified signal contradicts interpolation unless a section in one of the two orientations is large. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [DecidableEq H] [Nonempty H] {E : I ↪ H} {F : J ↪ H}
  {v : W → Vec J} {u₀ : W → Vec K} {C₀ : ℝ} {G : ℕ → ℝ}

variable (h : Localize.Prepared μ x y n D ξ K₁)

theorem forced_section (hd : 1 ≤ D) (hξ : 0 < ξ) (K₁ c C : ℝ) (G : ℕ → ℝ) :
    ∃ M η N : ℝ, 0 < M ∧ 0 < η ∧ ∀ n : ℝ, N ≤ n →
      ∀ {W I J : Type} [Fintype W] [Fintype I] [Fintype J]
        {μ : Weights W} {x : W → Vec I} {y : W → Vec J},
        Localize.Prepared μ x y n D ξ K₁ → Source μ x n c C →
        Envelope μ x G → Envelope μ y G → Alternative μ x y n M η := by
  have hδ := Localize.Prepared.signal_pos (zero_lt_one.trans_le hd) hξ
  have hp := zero_le_one.trans (scale_large hd K₁)
  obtain ⟨L,hl,ht⟩ := Slots.interpolate hδ C c hp (stepEnvelope K₁ G)
    (by decide : Sum.inl false ∈ colors) (by decide : Sum.inl true ∉ colors)
  have hl' : 0 < L := by linarith
  refine ⟨cap (familyEnvelope K₁ G),threshold K₁ L,2*L,cap_pos _,threshold_pos _ hl',?_⟩
  intro n hn W I J _ _ _ μ x y h hs hx hy
  by_contra he
  let U := (I ⊕ J) ⊕ Unit
  have : Nonempty U := ⟨.inr ()⟩
  let E : I ↪ U := Function.Embedding.inl.trans Function.Embedding.inl
  let F : J ↪ U := Function.Embedding.inr.trans Function.Embedding.inl
  have hw := weak_of_not h hx hy he
  have hc := amplifier_cuts h E F hw (threshold_cost hd hl' h.first.power K₁)
  have hu := ht n hn hs (amplifier_inputs h hx hy E F) hc
  exact (not_lt_of_ge (le_abs_self _)) ((amplifier_signal h hξ E F).trans' hu)

end Fork

end Localize

end Residual

end Subthree.Frob
