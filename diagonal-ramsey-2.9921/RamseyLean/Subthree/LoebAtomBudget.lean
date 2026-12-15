import Subthree.LoebOrderAtoms

/-! Separate the total variance term from the part of the log transform that vanishes to third order. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

def charge (a : ℝ) := a^2/2

def higherAtom (a t : ℝ) := Marginal.atom a t - charge a * (t^2/2)

def logValue (V : ℝ) (c : ℕ → ℝ) (t : ℝ) :=
  V * (t^2/2) + ∑' i, higherAtom (c i) t

lemma charge_nn (a : ℝ) : 0 ≤ charge a := by unfold charge; positivity

lemma higher_zero (t : ℝ) : higherAtom 0 t = 0 := by simp [higherAtom,charge,Marginal.atom]

structure AtomBound (V : ℝ) (c : ℕ → ℝ) : Prop where
  sorted : Antitone c
  nonneg : ∀ i, 0 ≤ c i
  bound : ∀ S : Finset ℕ, ∑ i ∈ S, charge (c i) ≤ V

lemma below_pole {V : ℝ} (h : AtomBound V c) (ht : c 0 * t < 1) (i : ℕ) :
    c i * t < 1 := by
  rcases le_total t 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (h.nonneg i) hn).trans_lt zero_lt_one
  exact (mul_le_mul_of_nonneg_right (h.sorted (Nat.zero_le i)) hn).trans_lt ht

def second (ν : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ^ 2 ∂ν

structure OrderedLaw (ν : Measure Ω) (X : Ω → ℝ) where
  c : ℕ → ℝ
  budget : AtomBound (second ν X) c
  meas : Measurable X
  transform : ∀ t : ℝ, c 0 * t < 1 →
    mgf X ν t = exp (logValue (second ν X) c t)

end Subthree.Frob.Loeb
