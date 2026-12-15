import Subthree.SmallException

/-! A maximal exceptional family has no exceptional unit vector in its orthogonal complement. -/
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

theorem maximal_axes (hs : Scarce μ x n ε δ) :
    ∃ (J : Type) (_ : Fintype J) (u₁ : J → Vec I), Axial u₁ ∧
      (Fintype.card J:ℝ) ≤ δ*n^2 ∧
      ∀ v, ‖v‖ = 1 → (∀ j, ⟪u₁ j,v⟫ = 0) → n*μ.mean (hit x ε v) < ε := by
  classical
  let P : ℕ → Prop := fun l => ∃ (J : Type) (_ : Fintype J) (u₁ : J → Vec I),
    Axial u₁ ∧ (∀ j, Large μ x n ε (u₁ j)) ∧ Fintype.card J = l
  have h₀ : P 0 := ⟨Empty,inferInstance,fun _ => 0,
    ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩,fun i => Empty.elim i,Fintype.card_empty⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (δ*n^2)
  have hbound (l : ℕ) (hl : P l) : l ≤ N := by
    obtain ⟨J,e,u₁,hu,hh,rfl⟩ := hl
    exact_mod_cast (hs u₁ hu hh).trans hN.le
  obtain ⟨J,e,u₁,hu,hh,hJ⟩ := Nat.findGreatest_spec (Nat.zero_le N) h₀
  refine ⟨J,e,u₁,hu,hs u₁ hu hh,?_⟩
  intro v hv ho
  by_contra! h
  have hg : P (Fintype.card J+1) := by
    refine ⟨Option J,inferInstance,_,extend hu hv ho,?_,Fintype.card_option⟩
    rintro (_|i)
    · exact h
    exact hh i
  have hr := Nat.le_findGreatest (hbound _ hg) hg
  rw [← hJ] at hr
  exact (Nat.lt_succ_self _).not_ge hr

end Flat

end Residual

end Subthree.Frob
