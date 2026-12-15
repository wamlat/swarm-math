import Subthree.FlagDetection

/-! A finite bound on self matches forces every exceptional orthogonal family to have small cardinality. -/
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

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

def Quiet (μ : Weights W) (x : W → Vec I) (m k : ℕ) (B δ : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (f : W → J → ℝ),
    Labels.Family μ f m k B →
    μ.avg (fun i j => matchesAt f f i j * kernel x i j) ≤ δ

def Scarce (μ : Weights W) (x : W → Vec I) (n ε δ : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (u₁ : J → Vec I), Axial u₁ →
    (∀ j, Large μ x n ε (u₁ j)) → (Fintype.card J:ℝ) ≤ δ*n^2

theorem scarce (he : 0 < ε) (hx : Prior μ x m d b a C) (hp : Projected μ x m q)
    (hc : Constants ε d b q k B) (ht : Quiet μ x m k B (δ*ε^4)) :
    Scarce μ x m ε δ := by
  classical
  intro J _ u₁ hu hh
  have hf := flag_family he hu hx hp hh hc
  apply le_of_mul_le_mul_right _ (show 0 < ε^4 by positivity)
  exact ((count_lb hx.power he hu hh).trans
    (mul_le_mul_of_nonneg_left (ht _ hf) (sq_nonneg _))).trans_eq (by ring)

omit [Fintype J] in
lemma extend {v : Vec I} (hu : Axial u₁) (hv : ‖v‖ = 1) (hp : ∀ j, ⟪u₁ j,v⟫ = 0) :
    Axial (fun i : Option J => i.elim v u₁) := by
  constructor
  · rintro (_|i)
    · exact hv
    exact hu.unit i
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · exact (real_inner_comm _ _).trans (hp j)
  · exact hp i
  exact hu.perp i j fun e => h (congrArg some e)

end Flat

end Residual

end Subthree.Frob
