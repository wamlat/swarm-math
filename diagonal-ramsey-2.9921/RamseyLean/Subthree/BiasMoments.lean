import Subthree.BiasConvolution

/-! The moment recursion at a count slot becomes a quadratic recursion after summing over Gaussian slots. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {X Y : ℕ → ℝ} {t u : ℝ}

lemma Generates.conv (hx : Generates X t u) (hy : ∀ k, 3 ≤ k → Y k = 0) :
    Generates (Bias.conv Y X) t (multiplier Y t * u) := by
  rw [funext (conv_eq hy X),multiplier,sum_mul]
  apply generates_sum (F := fun k n => Y k * Bias.place k X n)
  intro k _
  rw [mul_assoc]
  exact (hx.place k).scale _

structure Mixed (M C : ℕ → ℕ → ℝ) : Prop where
  higher : ∀ i k, 3 ≤ k → C i k = 0
  root : ∀ r n, M (r+1) n =
    ∑ j ∈ range (r+1), (r.choose j:ℝ) * conv (C (r-j)) (M j) n

variable {M C : ℕ → ℕ → ℝ} {F : ℕ → ℝ → ℝ}

lemma Mixed.sum (h : Mixed M C) (hF : ∀ j, Generates (M j) t (F j t)) (r : ℕ) :
    F (r+1) t = ∑ j ∈ range (r+1), ((r.choose j:ℝ)*multiplier (C (r-j)) t)*F j t := by
  have hx := hF (r+1)
  rw [funext (h.root r)] at hx
  apply HasSum.unique hx
  apply generates_sum (F := fun j n => (r.choose j:ℝ)*conv (C (r-j)) (M j) n)
  intro j _
  rw [mul_assoc]
  exact ((hF j).conv (h.higher _)).scale _

end Subthree.Frob.Loeb.Bias
