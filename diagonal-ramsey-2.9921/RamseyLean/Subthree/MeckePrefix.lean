import Subthree.MeckeBox

/-! A joint test of the regular variable and all counts can see the prefix box through deterministic insertion. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}
open ProbabilityTheory Poisson
variable {G : Ω → Ξ}

def Paths.Independent (D : Paths Ω) (P : Measure Ω) (G : Ω → Ξ) :=
  ∀ s, IndepFun G (D.array s) P

variable [IsFiniteMeasure P]

theorem Paths.Law.prefix_insert (hp : D.Law P) (hg : Measurable G)
    (hi : D.Independent P G) (h : r ≤ s) (a : Fin k → Mark s)
    {H : Ξ × (Mark s → ℕ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z in Prod.snd ⁻¹' box a, H (G z.1,D.array s z.1) ∂D.joint r Set.univ k P =
      D.draw r k P (box a) * ∫⁻ ω, H (G ω,D.array s ω + orderVector a) ∂P := by
  rw [D.box_integral r a P (f := fun ω => H (G ω,D.array s ω))
    (hH.comp (hg.prodMk (hp.array_meas s)))]
  by_cases ha : ∀ j, inside h (a j)
  · simp_rw [D.matching_density ha]
    have he : D.draw r k P (box a) =
        factor P (Prefix.counts D.data s) (levels a) (orderVector a) := by
      rw [hp.factor_cylinders ha,draw,← hp.joint_marginal,hp.joint_box h]
    rw [he]
    exact (hp.factorials s).with_regular (order_out a) hg (hi s) hH
  have he : D.draw r k P (box a) = 0 := by
    rw [draw,← hp.joint_marginal,D.joint_box]
    simp only [D.outside_count ha,card_empty,Nat.cast_zero,lintegral_zero]
  simp only [he,D.outside_count ha,card_empty,Nat.cast_zero,zero_mul,lintegral_zero]

end Subthree.Frob.Prefix
