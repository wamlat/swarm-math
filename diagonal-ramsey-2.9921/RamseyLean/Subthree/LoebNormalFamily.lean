import Subthree.LoebDualPi

/-! Work with measurable centred Gaussian families, with no restrictions on singular covariance or repeated coordinates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

structure Family (ν : Measure Ω) (H : J → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (H i)
  lp : ∀ i, MemLp (H i) 2 ν
  normal : JointNormal ν H

theorem GaussianMoments.family [IsProbabilityMeasure ν] (h : GaussianMoments ν H)
    (hm : ∀ i, Measurable (H i)) : Family ν H :=
  ⟨hm,h.entry_lp,h.normal⟩

lemma linear_meas (hm : ∀ i, Measurable (H i)) (c : A → ℝ) (s : A → J) :
    Measurable (linear c s H) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (hm (s i))

lemma Family.linear_lp (h : Family ν H) (c : A → ℝ) (s : A → J) :
    MemLp (linear c s H) 2 ν :=
  memLp_finsetSum univ (f := fun i ω => c i * H (s i) ω) fun i _ => (h.lp (s i)).const_mul _

lemma Family.projection (h : Family ν H) (c : A → ℝ) (s : A → J) :
    Normal ν (linear c s H) :=
  h.normal A c s

theorem Family.two_forms (h : Family ν H) (c : A → ℝ) (s : A → J)
    (d : B → ℝ) (t : B → J) : NormalPair ν (linear c s H) (linear d t H) := by
  intro a b
  let e := Sum.elim (fun i => a * c i) (fun j => b * d j)
  have he : (fun ω => a * linear c s H ω + b * linear d t H ω) =
      linear e (Sum.elim s t) H := by
    funext ω
    simp only [linear,e,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]
  rw [he]
  exact h.projection _ _

end Subthree.Frob.Loeb
