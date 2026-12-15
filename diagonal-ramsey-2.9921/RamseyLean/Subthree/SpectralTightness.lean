import Subthree.SortedTail

/-! Uniform version of the intermediate spectrum theorem with arbitrary orderings of tied eigenvalues. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable [DecidableEq J] {δ' ρ n₀ : ℝ}

lemma ordered_exists (μ : Weights W) (x : W → Vec I) :
    ∃ e : Fin (Fintype.card W) ≃ W, Antitone (frequency μ x ∘ e) := by
  let p := (Fintype.equivFin W).symm
  let f := fun i => -(frequency μ x (p i))
  refine ⟨(Tuple.sort f).trans p,?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)

def Tight (u η c ρ n₀ H₀ : ℝ) : Prop :=
  ∀ {W V J : Type} [Fintype W] [Fintype V] [Fintype J] [DecidableEq W] [DecidableEq J]
    {μ : Weights W} {ν : Weights V} {T : W → V → ℝ} {n r : ℝ},
    Weighted.Input μ ν T n r u η c → n₀ ≤ n → ∀ y : W → Vec J,
      (Matrix.of (Weighted.gram ν T r) - Matrix.of (kernel y)).PosSemidef →
        ∀ H : ℝ, H₀ ≤ H → after μ y n H < ρ

theorem spectral_tightness (u η c : ℝ) (hp : 0 < ρ) :
    ∃ n₀ H₀ : ℝ, 1 ≤ n₀ ∧ 1 ≤ H₀ ∧ Tight u η c ρ n₀ H₀ := by
  obtain ⟨n₀,t,δ,hn,ht,hd,hu⟩ := uniform_slice u η c hp
  let M := Weighted.momentBound (tailRate u η c) (2*Weighted.rowBudget u η) 4
  refine ⟨n₀,max (M/δ^2) (t^2),hn,(one_le_pow₀ ht).trans (le_max_right _ _),?_⟩
  intro W V J _ _ _ _ _ μ ν T n r hi hk y hy H hH
  obtain ⟨hm,ht'⟩ := max_le_iff.mp hH
  exact (after_le hd (dominated_prior hi hy).1 hm ht').trans_lt (hu hi hk y hy)

end Band

end Residual

end Subthree.Frob
