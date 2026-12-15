import Subthree.SpectralWindow

/-! Selection by a closed interval, with common endpoints in row space and coefficient space. -/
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

def slice (μ : Weights W) (x : W → Vec I) (n t δ : ℝ) :=
  ofSet μ x {z | t^2 ≤ n*z ∧ z ≤ δ}

lemma keep_slice (z : ℝ) :
    let D := slice μ x n t δ
    (D.keep z = 0 ∨ D.keep z = 1 ∧ t^2 ≤ n*z ∧ z ≤ δ) ∧
      (t^2 ≤ n*z → z ≤ δ → D.keep z = 1) := by
  classical
  simp only [slice,ofSet,Set.mem_ofPred_eq]
  split
  · simp_all
  · simp_all

lemma slice_bounds (hd : 0 ≤ δ) :
    let D := slice μ x n t δ
    (∀ l, D.value l ≤ δ) ∧ (∀ l, D.g n l = 0 ∨ t^2 ≤ D.g n l) := by
  let E := slice μ x n t δ
  change (∀ l, E.value l ≤ δ) ∧ (∀ l, E.g n l = 0 ∨ t^2 ≤ E.g n l)
  have hh (z : ℝ) : E.keep z = 0 ∨ E.keep z = 1 ∧ t^2 ≤ n*z ∧ z ≤ δ :=
    (keep_slice (μ := μ) (x := x) (n := n) (t := t) (δ := δ) z).1
  constructor
  · intro l
    rcases hh (E.basis.e l) with h|⟨h,_,hu⟩
    · simpa only [value,pick,h,zero_mul] using hd
    simpa only [value,pick,h,one_mul] using hu
  intro l
  rcases hh (E.basis.e l) with h|⟨h,hl,_⟩
  · left
    simp only [g,value,pick,h,zero_mul,mul_zero]
  right
  simpa only [g,value,pick,h,one_mul] using hl

end Band

end Residual

end Subthree.Frob
