import Subthree.FixedPositions

/-! Right multiplication preserves every product decomposition over slots confined to the left. -/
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

variable {E H : Type} {G : Matrix J K ℝ}

variable (g : B ⊕ C₀ ≃ A) (k : B ⊕ D₀ ≃ E) (q' : E → Prop)

variable [Fintype D₀] [DecidableEq D₀]

lemma keep_factors (hq : ∀ d, ¬ q' (k (.inr d))) {z : Vec (E → I)}
    (hz : Factors q' z) (P : Matrix (D₀ → I) (C₀ → I) ℝ) :
    Factors (fixed g k q') (fold (glue g I) (flat (glue k I) z * P)) := by
  obtain ⟨u,v,he,hu,hv⟩ := hz
  rcases isEmpty_or_nonempty (D₀ → I) with hh|hy
  · exact ⟨fun _ => 0,fun _ => 0,fun _ => by simp [fold,Tensor.vec,Matrix.mul_apply],
      fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨y⟩ := hy
  refine ⟨fun t => u (put g k t y),
    fun t => ∑ w, v (put g k t w) * P w ((glue g I).symm t).2,?_,?_,?_⟩
  · intro t
    change (flat (glue k I) z * P) _ _ = _
    rw [Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change z (put g k t w) () * _ = _
    rw [he,hu _ _ (put_true g k q' hq t t w y (fun _ _ => rfl)),mul_assoc]
  · exact fun t s h => hu _ _ (put_true g k q' hq t s y y h)
  intro t s h
  have hl : ((glue g I).symm t).2 = ((glue g I).symm s).2 := by
    funext c
    apply h (g (.inr c))
    rintro ⟨b,hb,_⟩
    exact Sum.inl_ne_inr (g.injective hb)
  refine sum_congr rfl fun w _ => ?_
  exact congrArg₂ (· * ·) (hv _ _ (put_false g k q' t s w h)) (congrArg (P w) hl)

end Retain

end Residual

end Subthree.Frob
