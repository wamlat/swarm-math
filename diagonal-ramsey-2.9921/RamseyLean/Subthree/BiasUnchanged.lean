import Subthree.BiasDominatedLimit

/-! Unchanged variables need no additional domination hypothesis. Their powers are controlled by a single joint moment law. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}
variable {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
  {F : ℕ → J → Ω' → ℝ}
variable {F : ℕ → J → Ω → ℝ} {V : J → Ω → ℝ}

lemma powers_of_law (h : MomentLaw ν H) (j : J) (hm : Measurable (H j)) :
    Powers ν (H j) := by
  refine ⟨hm,fun n => ?_⟩
  have hi := h.integrable (fun _ : Fin n => j)
  simpa only [monomial,prod_const,card_univ,Fintype.card_fin] using!
    (show Integrable (fun ω => monomial H (fun _ : Fin n => j) ω) ν from hi)

lemma Powers.abs (h : Powers ν X) : Powers ν (fun ω => |X ω|) := by
  refine ⟨continuous_abs.measurable.comp h.meas,fun n => ?_⟩
  simpa only [Real.norm_eq_abs,abs_pow] using (h.int n).norm

lemma Dominated.fixed (h : ∀ j, Powers ν (H j)) :
    Dominated ν (fun _ => H) H where
  meas _ j := (h j).meas
  target j := (h j).meas
  majorant j := ⟨_,(h j).abs,fun _ => Eventually.of_forall fun _ => le_rfl⟩
  point _ := Eventually.of_forall fun _ => tendsto_const_nhds

lemma Dominated.stable (hf : ∀ i j, Measurable (F i j)) (hh : ∀ j, Measurable (H j))
    (hv : Powers ν X) (hb : ∀ j i, ∀ᵐ ω ∂ν, |F i j ω| ≤ X ω)
    (hs : ∀ j, ∀ᵐ ω ∂ν, ∀ᶠ i in atTop, F i j ω = H j ω) :
    Dominated ν F H where
  meas := hf
  target := hh
  majorant j := ⟨X,hv,hb j⟩
  point j := (hs j).mono fun _ hw => tendsto_const_nhds.congr' (hw.mono fun _ hi => hi.symm)

end Subthree.Frob.Loeb.Bias
