import Subthree.BiasSeries

/-! Shifting a moment sequence by a fixed number of Gaussian slots multiplies its exponential series by a monomial. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {X Y : ℕ → ℝ} {t u : ℝ}

def Generates (X : ℕ → ℝ) (t u : ℝ) :=
  HasSum (fun n => (t^n / n.factorial)*X n) u

def place (k : ℕ) (X : ℕ → ℝ) (n : ℕ) := (n.choose k:ℝ) * X (n-k)

lemma placement (t : ℝ) (n k : ℕ) :
    (t^(n+k) / (n+k).factorial) * ((n+k).choose k:ℝ) =
      (t^k / k.factorial) * (t^n / n.factorial) := by
  have he : (((n+k).choose k:ℝ) * n.factorial * k.factorial) = (n+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  rw [pow_add]
  field_simp
  linear_combination t^n * t^k * he

lemma Generates.place (hx : Generates X t u) (k : ℕ) :
    Generates (Bias.place k X) t ((t^k / k.factorial)*u) := by
  unfold Generates at hx ⊢
  rw [← hasSum_nat_add_iff' k,sum_eq_zero (fun n hn => by
    simp only [Bias.place,Nat.choose_eq_zero_of_lt (mem_range.mp hn),
      Nat.cast_zero,zero_mul,mul_zero]),sub_zero]
  apply (hx.mul_left (t^k / k.factorial)).congr_fun
  intro n
  rw [Bias.place,Nat.add_sub_cancel,← mul_assoc,placement,mul_assoc]

end Subthree.Frob.Loeb.Bias
