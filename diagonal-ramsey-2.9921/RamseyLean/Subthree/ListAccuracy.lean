import Subthree.ListEstimate

/-! It suffices to predict one corrected row coefficient with small mean-square error. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

def rowSignal (μ : Weights W) (x y : W → Vec I) := μ.mean fun i => ⟪x i,y i⟫

def Accurate (μ : Weights W) (N B L₀ : ℝ) (x y : W → Vec I)
    (y₀ : (Fin n → W) → Vec I) :=
  (n*rowSignal μ x y-signal μ x y₀)^2 ≤ B*(n*N)^2/L₀

variable {L₀ : ℝ}

lemma accuracy (hx : Source μ x N c C) (h : Schedule n N s L₀ m)
    {g : W → Vec I}
    (hg : energy μ (fun i => y i-g i) ≤ B*N/L₀)
    (hy : signal μ x y₀ = n*rowSignal μ x g) :
    Accurate μ N (C*B) L₀ x y y₀ := by
  unfold Accurate
  rw [hy,← mul_sub,mul_pow]
  have he := Residual.Localize.mean_cs μ x (fun i => y i-g i)
  simp only [inner_sub_right,Weights.mean_sub] at he
  have hc := hx.cost
  have hn := h.size
  have hh := he.trans (mul_le_mul hx.length hg (energy_nonneg _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))).trans_eq (by ring)

def rowPrice (B C c : ℝ) (m : ℕ) := 2*(listPrice B C c m+B)

theorem Schedule.row_bound (h : Schedule n N s L₀ m) (hx : Source μ x N c C)
    (hb : Budget μ N B L₀ m y₀ u₀ T P) (ha : Accurate μ N B L₀ x y y₀) :
    rowSignal μ x y^2 ≤ rowPrice B C c m*N^2/s := by
  have hh := h.estimate hx hb
  have ht := (scale_limits h.large m).trans_eq h.level.symm
  have he := ha.trans (div_le_div_of_nonneg_left
    (mul_nonneg hb.nonneg (sq_nonneg _)) h.pos ht)
  have hp := zero_lt_one.trans_le h.count
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have hg := sq_nonneg (2*signal μ x y₀-n*rowSignal μ x y)
  have hu : (n:ℝ)^2*rowSignal μ x y^2 ≤
      2*(signal μ x y₀ ^2 + (n*rowSignal μ x y-signal μ x y₀)^2) := by
    linarith only [hg]
  exact (hu.trans (mul_le_mul_of_nonneg_left (add_le_add hh he) zero_le_two)).trans_eq
    (by unfold rowPrice; ring)


end Coupling

end Subthree.Frob
