import Subthree.MaskedFit

/-! The square test has asymptotically nonnegative pairing with the graph overlap, uniformly for regular arrays and bounded nonnegative multipliers. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Ent.Normal Frob.Tensor

theorem square_sign (j : Bool) {A D ε : ℝ} (B : ℝ) (ha : 1 ≤ A)
    (hd : 1 ≤ D) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ {I : Type} [Fintype I] {x z : R.Row i → Vec I}
      {f g : R.Row i → ℝ},
      Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
      Quad.Fit (R.rowWeights i) z (R.pwr i) A B →
      (∀ w, f w ∈ Set.Icc 0 D) → (∀ w, g w ∈ Set.Icc 0 D) →
      -ε ≤ (R.pwr i : ℝ) * (R.rowWeights i).avg (fun a b =>
        f a * g b * (R.x i).X j a b * ⟪x a,z b⟫^2) := by
  classical
  have hm : 1 ≤ D*A := one_le_mul_of_one_le_of_one_le hd ha
  let c := R.cap j (D*A)
  have hu : Tendsto (fun t : ℝ => t^2 + 2*c*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id : ContinuousAt (fun t : ℝ => t) 0) (s := Set.Ioi 0)).pow 2).add
        ((tendsto_nhdsWithin_of_tendsto_nhds
          (continuousAt_id : ContinuousAt (fun t : ℝ => t) 0) (s := Set.Ioi 0)).const_mul (2*c))
  obtain ⟨t,ht,hε⟩ := (eventually_mem_nhdsWithin.and (hu.eventually (gt_mem_nhds he))).exists
  have ht' : 0 < t := ht
  filter_upwards [R.responses j (D^4*B) hm (sq_pos_of_pos ht'),R.matrix_input j]
    with i hi hi' I _ x z f g hx hz hf hg
  have h₁ := hi.1 (hx.masked hd hf)
  have h₂ := hi.1 (hz.masked hd hg)
  refine (neg_le_neg (le_of_lt hε)).trans ?_
  refine (h₁.gram h₂ (R.cap_pos j hm).le ht'.le hx.power hi'.low).trans_eq ?_
  congr 1
  apply congrArg (R.rowWeights i).avg
  funext a b
  rw [Quad.masked_pair hf hg,State.X,columnWeights]
  ring

end Subthree.Run
