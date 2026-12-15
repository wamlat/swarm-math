import Subthree.ClassTest

/-! An independent sign on each coordinate. Its linear tilt has
second moment at most the exponential of the squared length. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

def fair : Weights Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num

def sign (u : Bool) : ℝ := if u then 1 else -1
def bias (x : ℝ) (u : Bool) := 1+x*sign u
def spin (x : ℝ) (u : Bool) : ℂ := 1 + ((x*sign u : ℝ) : ℂ) * Complex.I

lemma bias_nn {x : ℝ} (h : |x| ≤ 1) (u : Bool) : 0 ≤ bias x u := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  cases u <;> simp [bias,sign] <;> linarith

lemma bias_mass (x : ℝ) : fair.mean (bias x) = 1 := by
  simp [Weights.mean,bias,fair,sign]
  ring

lemma bias_square (x : ℝ) : fair.mean (fun u => bias x u ^ 2) ≤ exp (x^2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_eq
  simp [Weights.mean,bias,fair,sign]
  ring

lemma spin_square (x : ℝ) (u : Bool) : ‖spin x u‖^2 ≤ exp (x^2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases u <;> simp [spin,sign] <;> exact le_of_eq (by ring)

lemma spin_mean (x y : ℝ) :
    ∑ u, ((fair.mass u * bias x u : ℝ) : ℂ) * spin y u =
      1 + ((x*y : ℝ) : ℂ) * Complex.I := by
  simp [fair,bias,spin,sign]
  ring

end Subthree.Signs
