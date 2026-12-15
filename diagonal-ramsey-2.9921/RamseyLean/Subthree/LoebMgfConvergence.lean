import Subthree.LoebAtomConvergence

/-! Convergence of the approximating moment generating functions below the limiting pole. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

variable {F : ℕ → Ω → ℝ}

def HasTransformLimit (ν : Measure Ω) (F : ℕ → Ω → ℝ) (t a : ℝ) :=
  Tendsto (fun n => mgf (F n) ν t) U (𝓝 a) ∧
    ∀ᶠ n in U, Integrable (fun ω => exp (t * F n ω)) ν

theorem transform_limit (L : ∀ n, OrderedLaw ν (F n))
    (h : AtomBound V c) (hd : Tendsto (fun n => second ν (F n)) U (𝓝 V))
    (hr : ∀ i, Tendsto (fun n => (L n).c i) U (𝓝 (c i))) (ht : c 0*t < 1) :
    HasTransformLimit ν F t (exp (logValue V c t)) := by
  have he := ((hr 0).mul_const t).eventually (gt_mem_nhds ht)
  have hl := logValue_tendsto (fun n => (L n).budget) h hd hr ht
  refine ⟨((Real.continuous_exp.tendsto _).comp hl).congr' (he.mono fun n hn => ((L n).transform t hn).symm),?_⟩
  filter_upwards [he] with n hn
  apply Integrable.of_integral_ne_zero
  exact ((L n).transform t hn).trans_ne (exp_pos _).ne'

lemma larger_param (ht : a*t < 1) : ∃ q : ℝ, 1 < q ∧ a*(q*t) < 1 := by
  have hl : Continuous (fun q : ℝ => a*(q*t)) := by fun_prop
  have hh : (fun q : ℝ => a*(q*t)) 1 < 1 := by simpa
  have he := (hl.continuousAt.eventually (gt_mem_nhds hh)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hi : ∀ᶠ q : ℝ in 𝓝[Set.Ioi 1] 1, 1 < q := self_mem_nhdsWithin
  exact (hi.and he).exists

end Subthree.Frob.Loeb
