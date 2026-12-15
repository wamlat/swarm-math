import Subthree.BiasGenerating

/-! A mixed cumulant supported on zero, one or two Gaussian slots contributes a quadratic multiplier. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {X Y : ℕ → ℝ} {t u : ℝ}

lemma Generates.scale (hx : Generates X t u) (c : ℝ) :
    Generates (fun n => c*X n) t (c*u) :=
  (HasSum.mul_left c hx).congr_fun fun _ => mul_left_comm _ _ _

lemma generates_sum {I : Type} {F : I → ℕ → ℝ} {g : I → ℝ} (S : Finset I)
    (h : ∀ i ∈ S, Generates (F i) t (g i)) :
    Generates (fun n => ∑ i ∈ S, F i n) t (∑ i ∈ S, g i) :=
  (hasSum_sum (f := fun i n => (t^n / n.factorial)*F i n) h).congr_fun
    fun _ => mul_sum _ _ _

def conv (Y X : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ) * Y k * X (n-k)

def multiplier (Y : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range 3, Y k * (t^k / k.factorial)

lemma mult_quad (Y : ℕ → ℝ) : QuadForm (multiplier Y) := by
  refine ⟨Y 0,Y 1,Y 2/2,fun t => ?_⟩
  norm_num [multiplier,sum_range_succ,Nat.factorial]
  ring

lemma conv_eq (hy : ∀ k, 3 ≤ k → Y k = 0) (X : ℕ → ℝ) (n : ℕ) :
    conv Y X n = ∑ k ∈ range 3, Y k * place k X n := by
  have he (k : ℕ) : (n.choose k:ℝ) * Y k * X (n-k) = Y k * place k X n := by
    rw [place]; ring
  simp only [conv,he]
  rcases le_total (n+1) 3 with h|h
  · apply sum_subset (range_mono h)
    intro k _ hk
    simp [place,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge
      (by intro he; exact hk (mem_range.mpr (Nat.lt_succ_of_le he))))]
  symm
  apply sum_subset (range_mono h)
  exact fun k _ hk => by rw [hy k (not_lt.mp (mt mem_range.mpr hk)),zero_mul]

end Subthree.Frob.Loeb.Bias
