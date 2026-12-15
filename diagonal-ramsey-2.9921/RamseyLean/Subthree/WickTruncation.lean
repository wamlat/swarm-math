import Subthree.WickDerivative

/-! Taylor approximation of a finite entry law with a moment bound on its error. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

def raw (ν : Measure ℝ) (k : ℕ) := ∫ x, x^k ∂ν

def trunc (m : ℕ → ℝ) (t : ℝ) (s : ℕ) : ℂ :=
  ∑ k ∈ range (2*s), (k.factorial : ℂ)⁻¹ * ((t:ℂ) * Complex.I)^k * (m k : ℂ)

def errorBound (m : ℕ → ℝ) (t : ℝ) (s : ℕ) : ℝ :=
  m (2*s) * t^(2*s) / (2*s-1).factorial

theorem trunc_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hv : ∀ k : ℕ, MemLp id k ν) {t : ℝ} (ht : 0 < t) {s : ℕ} (hs : 0 < s) :
    ‖charFun ν t - trunc (raw ν) t s‖ ≤ errorBound (raw ν) t s := by
  let n := 2*s-1
  have he : n+1 = 2*s := by omega
  have hb := taylor_bound (n := n) (by rw [he]; exact even_two_mul _) hv t ht
  rw [taylorWithinEval_charFun_zero (hv n),he] at hb
  exact hb

variable {ι : Type} {l : Filter ι} {m : ι → ℕ → ℝ} {a : ℕ → ℝ}

lemma tendsto_trunc (hm : ∀ k, Tendsto (fun i => m i k) l (𝓝 (a k))) (t : ℝ) (s : ℕ) :
    Tendsto (fun i => trunc (m i) t s) l (𝓝 (trunc a t s)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _

lemma tendsto_errorBound (hm : ∀ k, Tendsto (fun i => m i k) l (𝓝 (a k))) (t : ℝ) (s : ℕ) :
    Tendsto (fun i => errorBound (m i) t s) l (𝓝 (errorBound a t s)) :=
  ((hm (2*s)).mul_const _).div_const _

omit [DecidableEq A] [DecidableEq B] in
lemma empirical_raw (ν : Weights A) (z : A → Vec B) :
    raw (pairsLaw ν (Tensor.kernel z) : Measure ℝ) = gramMoment ν z := by
  funext k
  exact pairs_integral _ _ (fun y => y^k)


end Wick

end Subthree.Frob
