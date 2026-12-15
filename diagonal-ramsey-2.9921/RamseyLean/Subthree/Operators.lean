import Subthree.Hessian

/-! Put the two differential estimates directly in the notation of §4. -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Finset
open Overlaps.Cert (Arm)

variable {V : Type} [Fintype V] {p r ξ D : ℝ} {n : ℕ}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ}

def applyL (A : Arm V p r) (n : ℕ) (g : V → ℝ) (i : V) :=
  A.ν.mean (fun y => Matrix.L A n i y * g y)

lemma action (g : V → ℝ) (hg : A.ν.mean g = 0) :
    applyL A n g = fun i => (n:ℝ)*response A g i := by
  funext i
  have e (y : V) : Matrix.L A n i y*g y =
      ((n:ℝ)/A.Δ i) * (A.H i y * g y - A.ν.mean (A.H i)*g y) := by
    unfold Matrix.L; ring
  simp only [applyL,e,Weights.mean_scale,Weights.mean_sub,hg,mul_zero,sub_zero]
  unfold Weights.mean response
  simp_rw [mul_assoc]
  ring

lemma var_mul (μ : Weights V) (x : ℝ) (f : V → ℝ) :
    variance μ (fun i => x*f i) = x^2 * variance μ f := by
  simp only [variance,mul_pow,Weights.mean_scale]
  ring

variable (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
  (hx : 0 < ξ) (he : r*(1+ξ) = n)
include st hn hD hx he

theorem operator (g : V → ℝ) (hg : A.ν.mean g = 0) :
    (1-1/(n:ℝ))*variance μ (applyL A n g) ≤
      (r*ξ)*(1+ξ)*variance (A.ν.escort (1+ξ)) g := by
  rw [action g hg,var_mul]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have h := mul_le_mul_of_nonneg_left (curvature st hn hD hx he g hg) hp.le
  rw [show r*ξ*(1+ξ) = n*ξ by rw [mul_right_comm,he]]
  rw [show (1-1/(n:ℝ))*((n:ℝ)^2*variance μ (response A g)) =
      (n:ℝ)*((n:ℝ)-1)*variance μ (response A g) by field_simp]
  linarith only [h]

theorem density_ratio (y : V) :
    (A.ν.escort (1+ξ)).mass y ≤ A.ν.mass y * (1+1/A.β) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hm : μ.mean (fun i => Matrix.L A n i y) ≤
      μ.mean (fun i => (n:ℝ)/A.β*A.ratio i) := by
    apply μ.mean_except
    intro i hi
    have hd := st.active hD hn i hi
    have hv : 0 ≤ A.ν.mean (A.H i) := A.ν.mean_nonneg (fun v => (A.bounded i v).1)
    have hβ := A.bp
    rw [Matrix.L,Arm.ratio,show (n:ℝ)/A.β*(A.β/A.Δ i) = n/A.Δ i by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by linarith [(A.bounded i y).2])
  rw [Weights.mean_scale,(Scale.Maximal.shift st hD hn).1,mul_one] at hm
  have hb := mul_le_mul_of_nonneg_left hm (A.ν.nonneg y)
  rw [column_identity st hn hD hx he] at hb
  apply le_of_mul_le_mul_left _ hn'
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

end Subthree.Variation
