import Subthree.LoebChargeSeries

/-! Extract all ordered atom sizes on a single filter and retain the limiting variance budget. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable {D : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

lemma charge_tendsto {l : Filter ℕ} {f : ℕ → ℝ} (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun n => charge (f n)) l (𝓝 (charge x)) :=
  (h.pow 2).div_const 2

theorem extract_sizes (h : ∀ n, AtomBound (D n) (r n)) (ht : Tendsto D U (𝓝 V)) :
    ∃ c, AtomBound V c ∧ ∀ i, Tendsto (fun n => r n i) U (𝓝 (c i)) := by
  let c (i : ℕ) := Ultra.limit fun n => r n i
  have hh (i : ℕ) : Tendsto (fun n => r n i) U (𝓝 (c i)) := by
    apply Bounded.converges
    obtain ⟨L,hL⟩ := of_limit ht
    refine ⟨2*L+1,?_⟩
    filter_upwards [hL] with n hn
    exact ((h n).size i).trans (by linarith [le_abs_self (D n)])
  refine ⟨c,⟨?_,?_,?_⟩,hh⟩
  · exact fun i j hij => le_of_tendsto_of_tendsto' (hh j) (hh i)
      fun n => (h n).sorted hij
  · exact fun i => ge_of_tendsto' (hh i) fun n => (h n).nonneg i
  intro S
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum S (fun i _ => charge_tendsto (hh i)))
    ht fun n => (h n).bound S

end Subthree.Frob.Loeb
