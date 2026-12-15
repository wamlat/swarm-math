import Subthree.TransportForm

/-! Keep operator estimates for the three ways to designate an output of a trilinear form. -/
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

structure ThreeOps (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (b : ℝ) : Prop where
  cost : 0 ≤ b
  first : Op (form μ n x y z) b
  second : Op (form μ n y x z) b
  third : Op (form μ n z x y) b

lemma Prepared.base (h : Prepared μ x y n D ξ K₁) : ThreeOps μ n x x y K₁ :=
  ⟨h.level.le,h.primary,h.primary,h.secondary⟩

lemma ThreeOps.rotate (h : ThreeOps μ n x y z b) : ThreeOps μ n z x y b :=
  ⟨h.cost,h.third,flip_op h.cost h.first,flip_op h.cost h.second⟩

lemma ThreeOps.transport (h : ThreeOps μ n x y z b)
    {E : Matrix L J ℝ} {F : Matrix U K ℝ} (he : Op E 1) (hf : Op F 1) :
    ThreeOps μ n x (projectRows E y) (projectRows F z) b := by
  classical
  have hi : Op (1 : Matrix I I ℝ) 1 := by
    intro _ _ V
    rw [Matrix.one_mul,one_mul]
  have h₁ := h.cost
  rw [← Slots.project_id x]
  exact ⟨h₁,form_transport h.first h₁ hi he hf,form_transport h.second h₁ he hi hf,
    form_transport h.third h₁ hf hi he⟩

end Localize

end Residual

end Subthree.Frob
