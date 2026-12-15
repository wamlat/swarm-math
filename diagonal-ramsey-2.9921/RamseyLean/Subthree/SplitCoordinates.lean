import Subthree.GraphThirdVanish

/-! Identify the slots on either side of a cut with the indices contributed by the individual blocks. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

def part (e : Bool × D₀ ≃ A) (p : D₀ → Bool → Prop) :
    (Σ d, Pos (p d)) → A := fun t => e (t.2,t.1)

lemma part_inj (e : Bool × D₀ ≃ A) (p : D₀ → Bool → Prop) :
    Function.Injective (part e p) := by
  rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ h
  have he : (a,i) = (b,j) := e.injective h
  cases he
  rfl

theorem group_part (e : Bool × D₀ ≃ A) (p : D₀ → Bool → Prop) (u : B → A)
    (hu : Function.Injective u)
    (hp : ∀ d a, p d a ↔ ∃ b, u b = e (a,d)) :
    ∃ g : (Σ d, Pos (p d)) ≃ B, ∀ d a, u (g ⟨d,a⟩) = e (a,d) := by
  have hs (t : Σ d, Pos (p d)) : ∃ b, u b = part e p t :=
    (hp t.1 t.2).mp t.2.2
  choose f hf using hs
  have hi : Function.Injective f := fun i j h =>
    part_inj e p ((hf i).symm.trans ((congrArg u h).trans (hf j)))
  have ht : Function.Surjective f := by
    intro b
    obtain ⟨⟨a,d⟩,hb⟩ := e.surjective (u b)
    let t : Σ d, Pos (p d) := ⟨d,a,(hp d a).mpr ⟨b,hb.symm⟩⟩
    exact ⟨t,hu ((hf t).trans hb)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,ht⟩,fun d a => hf ⟨d,a⟩⟩

def pack (p : D₀ → Bool → Prop) (g : (Σ d, Pos (p d)) ≃ B) (I : Type) :
    (B → I) ≃ (∀ d, Pos (p d) → I) where
  toFun x d a := x (g ⟨d,a⟩)
  invFun y b := y (g.symm b).1 (g.symm b).2
  left_inv x := by funext b; simp
  right_inv y := by
    funext d a
    exact congrArg (fun t : Σ d, Pos (p d) => y t.1 t.2) (g.symm_apply_apply ⟨d,a⟩)

end Retain

end Residual

end Subthree.Frob
