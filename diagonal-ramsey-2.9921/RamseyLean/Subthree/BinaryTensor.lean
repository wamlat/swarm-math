import Subthree.JointWord

/-! Compose two tensors on disjoint leaf sets with a central bilinear map. -/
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
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

variable [Nonempty H]
  {T₀ : Matrix I (J × K) ℝ} {L₀ : Matrix J (A → H) ℝ} {R₁ : Matrix K (B → H) ℝ}
  {X : A → W → Vec H} {Y : B → W → Vec H}

def joinInput (A B H : Type) : (A → H) × (B → H) ≃ (A ⊕ B → H) where
  toFun p := Sum.elim p.1 p.2
  invFun u := (u ∘ Sum.inl,u ∘ Sum.inr)
  left_inv _ := rfl
  right_inv u := by funext l; cases l <;> rfl

def tree (T : Matrix I (J × K) ℝ) (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ) :
    Matrix I (A ⊕ B → H) ℝ :=
  Matrix.of fun i u => (T * kron L R) i (u ∘ Sum.inl,u ∘ Sum.inr)

omit [Nonempty H] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
  [Fintype I] [Fintype H] in
lemma tree_entry (T : Matrix I (J × K) ℝ) (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ)
    (i : I) (u : A → H) (v : B → H) :
    tree T L R i (Sum.elim u v) = ∑ p : J × K, T i p * (L p.1 u * R p.2 v) := rfl

omit [Nonempty H] in
lemma tree_norm (T : Matrix I (J × K) ℝ) (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ) :
    ‖tree T L R‖ = ‖T*kron L R‖ :=
  same_size (Equiv.refl I) (joinInput A B H) (fun _ _ => rfl)

omit [Nonempty H] in
lemma tree_bound (hL : Op L₀ b) (hR : Op R₁ b) (hb : 0 ≤ b) (hT : ‖T₀‖ ≤ n*D) :
    ‖tree T₀ L₀ R₁‖ ≤ b^2*D*n := by
  rw [tree_norm]
  have hh := Op.right (kron_op hL hR hb hb) (mul_nonneg hb hb) T₀
  exact (hh.trans (mul_le_mul_of_nonneg_left hT (mul_nonneg hb hb))).trans_eq (by ring)

end Fork

end Localize

end Residual

end Subthree.Frob
