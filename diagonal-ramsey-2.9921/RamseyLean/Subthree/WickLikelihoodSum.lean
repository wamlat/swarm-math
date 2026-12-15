import Subthree.RunWickCoefficient

/-! Collect by total degree and isolate all terms above the first degree. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

abbrev Label := Σ _ : ℕ, ℕ

def higher (m : ℕ) : Finset Label := (range m).sigma fun n => range (n+2+1)

def degreeCoeff (s : ℝ) (τ u : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ range (n+1), likelihoodCoeff s τ u p (n-p)

def truncation (s : ℝ) (τ u : ℕ → ℝ) (t : ℝ) (m : ℕ) :=
  ∑ n ∈ range (m+1), t^n * degreeCoeff s τ u n

lemma degree_zero (s : ℝ) (τ u : ℕ → ℝ) : degreeCoeff s τ u 0 = 1 := by
  simp [degreeCoeff,likelihoodCoeff,covarianceCoeff,hermite]

lemma degree_one (s : ℝ) (τ u : ℕ → ℝ) : degreeCoeff s τ u 1 = u 0 - u 1/2 := by
  norm_num [degreeCoeff,sum_range_succ,likelihoodCoeff,covarianceCoeff,hermite,slope]
  ring

lemma truncation_split (s : ℝ) (τ u : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    truncation s τ u t (m+1) =
      1 + t*(u 0 - u 1/2) +
        ∑ d ∈ higher m, t^(d.1+2) * likelihoodCoeff s τ u d.2 (d.1+2-d.2) := by
  rw [truncation,sum_range_succ',sum_range_succ',degree_zero,degree_one,pow_one,pow_zero,
    higher,sum_sigma]
  simp only [degreeCoeff,mul_sum]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
