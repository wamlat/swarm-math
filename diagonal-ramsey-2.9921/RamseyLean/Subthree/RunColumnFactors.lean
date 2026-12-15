import Subthree.FeatureLength

/-! The two common-neighborhood factors, interpolating only in the other color. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}

open Rates
variable {f g : ℕ → ℝ}

variable {Y : R.Keeps i} {σ₀ ρ₀ : Weights (R.Row i)}

variable {ξ : ℝ}

variable {Z : ∀ i, R.Keeps i} {π₀ θ μ₁ τ : ∀ i, Weights (R.Row i)}

variable {Γ : ∀ i, Bool → Weights (R.Col i)} {γ₀ : Bool → Weights (R.Col i)}


def mixing (j : Bool) (t : ℝ) (l : Bool) := if l = j then 1 else t

lemma mixing_range (j l : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mixing j t l ∈ Set.Icc (0:ℝ) 1 := by
  unfold mixing
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ht

def bias (R : Run P) (j : Bool) (t : ℝ) (l : Bool) (i : ℕ) (v : R.Row i) (y : R.Col i) :=
  mixing j t l * (R.restricted l i v y - 1)

def columnFactor (R : Run P) (j : Bool) (t : ℝ) (i : ℕ) (l : Bool) (v : R.Row i) (y : R.Col i) :=
  1 + R.bias j t l i v y

lemma columnFactor_mem (R : Run P) (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) (l : Bool)
    (v : R.Row i) (y : R.Col i) : R.columnFactor j t i l v y ∈ Set.Icc (0:ℝ) (1/R.c) := by
  obtain ⟨ha,hb⟩ := mixing_range j l ht
  have hc := (R.den_bounds l i).1.trans (R.den_bounds l i).2
  have hd := (one_le_div R.hc).mpr hc
  have hx := mul_nonneg ha (R.restricted_nn l i v y)
  have hy := (le_abs_self _).trans (R.restricted_bound l i v y)
  have he := mul_le_mul_of_nonneg_left hy ha
  unfold columnFactor bias
  have hm := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)
  exact ⟨by linarith only [hx,hb],by linarith only [he,hm]⟩

lemma bias_mean (R : Run P) (j : Bool) (t : ℝ) (l : Bool) (i : ℕ) (v : R.Row i) :
    (R.columnWeights l i).mean (R.bias j t l i v) = 0 := by
  unfold bias
  rw [Weights.mean_scale,Weights.mean_sub,R.restricted_mass,Weights.mean_const,sub_self,mul_zero]

lemma own_factor (R : Run P) (j : Bool) (t : ℝ) (i : ℕ) (v : R.Row i) :
    R.columnFactor j t i j v = R.restricted j i v := by
  funext y
  simp [columnFactor,bias,mixing]

end Subthree.Run
