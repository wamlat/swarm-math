import Subthree.PrimitiveRemainder

/-! Pairings of tensors. The induction is on cardinality and does
not require a choice of an ordering of the slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

lemma capture_step (hv : Vanish μ (same A T))
    (hp : ∀ f, Primitive (remainder h (image (mass A h f)))) : Captured h A := by
  intro f
  let t := image (mass A h f)
  obtain ⟨z,hz⟩ := representative (remainder h t)
  have hu : Primitive (image z) := by rw [hz]; exact hp f
  have he : ⟪image z,t⟫ = 0 := ((h.rows A).zero_iff z).mp (hv z hu) f
  rw [hz] at he
  have hc := (Submodule.mem_orthogonal' _ _).mp (remainder_perp h t) _
    ((pairs h A).starProjection_apply_mem t)
  have hz' : remainder h t = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪remainder h t,t - (pairs h A).starProjection t⟫ = 0
    rw [inner_sub_right,he,hc,sub_zero]
  change t ∈ pairs h A
  exact (sub_eq_zero.mp hz').symm ▸ (pairs h A).starProjection_apply_mem t

theorem pairings (hd : Diffuse μ T) {k : ℕ} (hv : NoPrimitive μ T k)
    (ha : 0 < Fintype.card A) (hk : Fintype.card A ≤ k) : Captured h A := by
  suffices hs : ∀ n : ℕ, ∀ (B : Type) [Fintype B] [DecidableEq B],
      0 < Fintype.card B → Fintype.card B ≤ k → Fintype.card B ≤ n → Captured h B from
    hs _ A ha hk le_rfl
  intro n
  induction n with
  | zero =>
    intro B _ _ hn _ hb
    omega
  | succ n ih =>
    intro B _ _ hn hb hs
    by_cases h₁ : Fintype.card B = 1
    · exact base_one h hd h₁
    by_cases h₂ : Fintype.card B = 2
    · exact base_two h h₂
    apply capture_step h (hv B (by omega) hb)
    exact primitive_remainder h hd (fun C _ _ hc he => ih C hc (by omega) (by omega))

theorem subgaussian_pairings (hd : Diffuse μ T) (hg : Growth μ T 1) [Nonempty A] :
    Captured h A :=
  pairings h hd (subgaussian_slots h hg (Fintype.card A)) Fintype.card_pos le_rfl

end Tensor
end Subthree.Frob
