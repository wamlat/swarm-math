import Subthree.TwoLegBound

/-! Transport matrix estimates across separate bijections of rows and columns. -/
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
variable {P Q R₀ S₀ : Type} [Fintype P] [Fintype Q] [Fintype R₀] [Fintype S₀]

variable {A : Matrix I J ℝ} {B : Matrix K L ℝ}

lemma same_size (e : K ≃ I) (f : L ≃ J) (h : ∀ i j, A (e i) (f j) = B i j) :
    ‖A‖ = ‖B‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square,← e.sum_comp]
  apply sum_congr rfl
  intro i _
  rw [← f.sum_comp]
  simp only [h]

lemma same_op (e : K ≃ I) (f : L ≃ J) (h : ∀ i j, A (e i) (f j) = B i j)
    (hb : Op B b) : Op A b := by
  intro M _ X
  let Y : Matrix L M ℝ := Matrix.of fun l k => X (f l) k
  have hn : ‖X‖ = ‖Y‖ := same_size f (Equiv.refl _) (fun _ _ => rfl)
  have he : ‖A*X‖ = ‖B*Y‖ := by
    apply same_size e (Equiv.refl _)
    intro i j
    rw [Matrix.mul_apply,Matrix.mul_apply,← f.sum_comp]
    simp only [h,Equiv.refl_apply,Y,Matrix.of_apply]
  rw [hn,he]
  exact hb Y

lemma same_action (e : K ≃ I) (f : L ≃ J) (h : ∀ i j, A (e i) (f j) = B i j)
    {u : Vec J} {v : Vec L} (hv : ∀ j, u (f j) () = v j ()) :
    ‖A*u‖ = ‖B*v‖ := by
  apply same_size e (Equiv.refl _)
  intro i j
  cases j
  rw [Matrix.mul_apply,Matrix.mul_apply,← f.sum_comp]
  simp only [h,hv,Equiv.refl_apply]

end Fork

end Localize

end Residual

end Subthree.Frob
