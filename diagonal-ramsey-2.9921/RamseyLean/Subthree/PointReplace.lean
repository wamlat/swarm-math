import Subthree.PointHybrid

/-! A coordinate test can be introduced into a joint factorial identity whenever its weighted one-variable formula holds. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}

def meanCount (μ : Measure Ω) (M : J → Ω → ℕ) (j : J) := ∫ ω, (M j ω:ℝ) ∂μ

def Replaces (μ : Measure Ω) (X : Ω → ℕ) (b : ℝ) (g : ℕ → ℝ) (d : ℝ) :=
  ∀ (w : Ω → ℝ) (c : ℝ), WeightedMoments μ X w b c → (∀ ω, 0 ≤ w ω) →
    Integrable (fun ω => w ω * g (X ω)) μ ∧ (∫ ω, w ω * g (X ω) ∂μ) = c * d

def testRows (M : J → Ω → ℕ) (g : J → ℕ → ℝ) (ω : Ω) (a : J) := g a (M a ω)

def factorialRows (M : J → Ω → ℕ) (ω : Ω) (a : J) (k : ℕ) : ℝ :=
  (M a ω).descFactorial k

def HybridLaw (μ : Measure Ω) (M : J → Ω → ℕ) (g : J → ℕ → ℝ) (b : J → ℝ)
    (S : Finset J) :=
  ∀ m : J → ℕ,
    Integrable (fun ω => hybrid S (testRows M g ω) (factorialRows M ω) m) μ ∧
    (∫ ω, hybrid S (testRows M g ω) (factorialRows M ω) m ∂μ) =
      hybrid S b (fun a k => meanCount μ M a ^ k) m

lemma factorials.start (h : factorials μ M) (g : J → ℕ → ℝ) (b : J → ℝ) :
    HybridLaw μ M g b ∅ := by
  intro m
  simpa only [hybrid,notMem_empty,ite_false,falling,factorialRows,meanCount] using! h m

end Subthree.Poisson
