import Subthree.GroupedCut

/-! A matrix sequence tested by small contractions retains this property under changing indices or multiplying on the right. -/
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

def MatrixLight (n : ℕ → ℕ) (r : ℕ) (M : ∀ i, Mats I J i) :=
  ∀ {L : ℕ → Type} [∀ i, Fintype (L i)] (X : Test J L), Thin n r X →
    Tendsto (fun i => ‖M i * X.val i‖) U (𝓝 0)

lemma MatrixLight.right (h : MatrixLight n r M₀) (T : Test J K) :
    MatrixLight n r (fun i => M₀ i * T.val i) := by
  intro _ _ X hx
  exact (h _ (hx.right T)).congr' (Eventually.of_forall fun i =>
    congrArg norm (Matrix.mul_assoc _ _ _).symm)

lemma MatrixLight.relabel (h : MatrixLight n r M₀) (e : ∀ i, K i ≃ I i) (f : ∀ i, L i ≃ J i) :
    MatrixLight n r (fun i => (M₀ i).submatrix (e i) (f i)) := by
  intro U₀ _ X hx
  let Y : Test J U₀ := ⟨fun i => (X.val i).submatrix (f i).symm (Equiv.refl _),
    X.bound.mono fun i hi => Slots.relabel_op hi zero_le_one (f i) (Equiv.refl _)⟩
  have hy : Thin n r Y := by
    apply hx.congr'
    filter_upwards with i
    have he : ‖X.val i‖ = ‖Y.val i‖ :=
      same_size (f i).symm (Equiv.refl _) (fun _ _ => rfl)
    rw [he]
  apply (h Y hy).congr'
  filter_upwards with i
  apply same_size (e i) (Equiv.refl _)
  intro j k
  rw [Matrix.mul_apply,← (f i).sum_comp,Matrix.mul_apply]
  simp only [Y,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.refl_apply]

end Retain

end Residual

end Subthree.Frob
