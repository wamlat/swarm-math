import Subthree.LoebAtomTail

/-! The sum of all higher order terms converges at each parameter below the first limiting pole. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable {D : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

theorem higher_tendsto (hh : ∀ n, AtomBound (D n) (r n)) (h : AtomBound V c)
    (hd : Tendsto D U (𝓝 V)) (hr : ∀ i, Tendsto (fun n => r n i) U (𝓝 (c i)))
    (ht : c 0*t < 1) :
    Tendsto (fun n => ∑' i, higherAtom (r n i) t) U (𝓝 (∑' i, higherAtom (c i) t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/3 := by positivity
  have h₁ := h.small.mul_const |t|
  have h₂ := (h.small.const_mul (2*|t|^3)).mul_const V
  rw [zero_mul] at h₁
  rw [mul_zero,zero_mul] at h₂
  obtain ⟨k,hk,hk'⟩ := ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (h₂.eventually (gt_mem_nhds hp))).exists
  have hk₁ := ((hr k).mul_const |t|).eventually (gt_mem_nhds hk)
  have hk₂ := (((hr k).const_mul (2*|t|^3)).mul hd).eventually (gt_mem_nhds hk')
  have hs := tendsto_finsetSum (range k) (fun i _ => higher_cont (hr i) (below_pole h ht i))
  filter_upwards [hk₁,hk₂,(Metric.tendsto_nhds.mp hs _ hp)] with n hn hn' hs'
  rw [Real.dist_eq] at hs' ⊢
  have h₃ := ((hh n).higher_tail hn.le).trans_lt hn'
  have h₄ := (h.higher_tail hk.le).trans_lt hk'
  rw [abs_lt] at h₃ h₄ hs' ⊢
  constructor <;> linarith

theorem logValue_tendsto (hh : ∀ n, AtomBound (D n) (r n)) (h : AtomBound V c)
    (hd : Tendsto D U (𝓝 V)) (hr : ∀ i, Tendsto (fun n => r n i) U (𝓝 (c i)))
    (ht : c 0*t < 1) :
    Tendsto (fun n => logValue (D n) (r n) t) U (𝓝 (logValue V c t)) :=
  (hd.mul_const _).add (higher_tendsto hh h hd hr ht)

end Subthree.Frob.Loeb
