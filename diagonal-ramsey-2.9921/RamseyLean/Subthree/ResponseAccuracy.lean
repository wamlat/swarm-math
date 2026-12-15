import Subthree.ResidualSum

/-! Choose the trace cutoff, number of terms, response accuracy and entropy rate before the graph size goes to infinity. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

variable {l : ℕ} {G : Type} [NormedAddCommGroup G]

variable {D p H : ℝ}

lemma small_positive {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : f 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ f t < ε :=
  (eventually_mem_nhdsWithin.and ((hf.tendsto.mono_left (nhdsWithin_le_nhds
    (s := Set.Ioi (0:ℝ)))).eventually (gt_mem_nhds h))).exists

lemma term_accuracy (c : ℝ) (he : 0 < ε) :
    ∃ (h : ℝ) (l : ℕ) (t : ℝ), 0 < h ∧ c ≤ l*h ∧ 0 < t ∧
      3 * (t^2 + h*c + (l:ℝ)^2 * (18*c*t)) ≤ ε := by
  obtain ⟨h,hh,h'⟩ := small_positive (f := fun h => 3*(h*c))
    (ε := ε) (by fun_prop) (by simpa)
  obtain ⟨l,hl⟩ := exists_nat_gt (c/h)
  obtain ⟨t,ht,ht'⟩ := small_positive
    (f := fun t => 3 * (t^2 + h*c + (l:ℝ)^2 * (18*c*t)))
    (ε := ε) (by fun_prop) (by simpa using h')
  exact ⟨h,l,t,hh,((div_lt_iff₀ hh).mp hl).le,ht,ht'.le⟩

lemma energy_accuracy (p D H a B c : ℝ) (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℝ in atTop,
      p * (D*n * ((log H + η*n*c)/a)) * (B/n^2) ≤ t^4 := by
  obtain ⟨η,he,hu⟩ := small_positive (f := fun η => p * (D * ((0 + η*c)/a)) * B)
    (ε := t^4) (by fun_prop) (by simpa using pow_pos ht 4)
  refine ⟨η,he,?_⟩
  have hn : Tendsto (fun n : ℝ => log H / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := ((((hn.add_const (η*c)).div_const a).const_mul D).const_mul p).mul_const B
  filter_upwards [hl.eventually (ge_mem_nhds hu),eventually_gt_atTop (0:ℝ)] with n h hz
  refine le_trans (le_of_eq ?_) h
  field_simp


end Partition

end Quad
end Subthree.Frob
