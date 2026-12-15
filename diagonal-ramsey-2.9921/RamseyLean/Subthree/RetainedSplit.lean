import Subthree.CoefficientSpectrum

/-! A retained eigenvalue is controlled by one of three terms according to its scale. -/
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

variable {ρ ξ : ℝ}

lemma split_scalar (hn : 0 < n) {w z : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (hz : 0 ≤ z) :
    w*(if z ≤ δ then z else 0)^2 ≤ w*(a/n)^2 +
      (if a ≤ n*z ∧ n*z ≤ t^2 then z^2 else 0) +
      (if t^2 ≤ n*z ∧ z ≤ δ then z^2 else 0) := by
  have h₀ : 0 ≤ w*(a/n)^2 := by positivity
  have h₁ : 0 ≤ (if a ≤ n*z ∧ n*z ≤ t^2 then z^2 else 0) := by split <;> positivity
  have h₂ : 0 ≤ (if t^2 ≤ n*z ∧ z ≤ δ then z^2 else 0) := by split <;> positivity
  split
  · next hd =>
      by_cases ha : a ≤ n*z
      · have h := mul_le_of_le_one_left (sq_nonneg z) hu
        rcases le_total (n*z) (t^2) with hl|hl
        · rw [ite_eq_left (And.intro ha hl)]
          exact h.trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
        rw [ite_eq_left (And.intro hl hd)]
        exact h.trans (le_add_of_nonneg_left (add_nonneg h₀ h₁))
      have hl : z ≤ a/n := (le_div_iff₀' hn).mpr (le_of_not_ge ha)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hl 2) hw).trans
        ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  exact add_nonneg (add_nonneg h₀ h₁) h₂

def tailMatrix (μ : Weights W) (x : W → Vec I) (δ : ℝ) :=
  (axesOf μ x).q.mat (fun l => if eigen μ x l ≤ δ then eigen μ x l else 0)

lemma retained_split (hn : 0 < n) {A : Matrix J (I × I) ℝ} (ha : Op A 1)
    (hA : ‖A‖^2 ≤ B*n^2) (a t δ : ℝ) :
    ‖A * tailMatrix μ x δ‖^2 ≤ B*a^2 +
      (fixed μ x n a (t^2)).mass + (slice μ x n t δ).mass := by
  let q := (axesOf μ x).q
  have hh := sum_le_sum (s := univ) fun l _ =>
    split_scalar (a := a) (t := t) (δ := δ) hn (q.retained_nn A l)
      (q.retained_one A ha l) (eigen_nonneg μ x l)
  rw [tailMatrix,Axes.retained_energy,fixed_mass,slice_coefficients,sum_filter,sum_filter]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,Axes.retained_total] at hh
  apply hh.trans
  apply add_le_add (add_le_add _ le_rfl) le_rfl
  exact (mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans_eq (by field_simp)

end Band

end Residual

end Subthree.Frob
