import Subthree.CellApproximation

/-! Every fixed positive cell inherits all Gram moments, with a comparison to the unconditioned moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} (h : HasMoments μ x)

include h in
lemma condition_moments (hp : 0 < prob μ E) : HasMoments (condition μ E) x := by
  intro s
  have ht := gram_lim h (Fin (2*s)) hp
  rw [Fintype.card_fin] at ht
  exact of_limit ht

include h in
lemma condition_compare (hp : 0 < prob μ E) (s : ℕ) :
    prob μ E ^ 2 * limit (fun i => gramMoment (condition μ E i) (x i) (2*s)) ≤
      limit (fun i => gramMoment (μ i) (x i) (2*s)) := by
  apply le_of_tendsto_of_tendsto' (((prob_lim μ E).pow 2).mul
    ((condition_moments h hp s).converges)) (h s).converges
  intro i
  exact pair_cut μ E i _ (fun _ _ => by rw [pow_mul,pow_right_comm]; positivity)

lemma condition_test (hp : 0 < prob μ E) (z : Seq (Cols I)) :
    Tendsto (fun i => (condition μ E i).mean fun w => ⟪z.val i,x i w⟫)
      U (𝓝 ⟪Ultra.image z,average h E⟫) := by
  rw [average,real_inner_smul_right]
  apply ((prob_lim μ E).inv₀ hp.ne' |>.mul (h.test z (indicator E))).congr'
  filter_upwards [(prob_lim μ E).eventually (lt_mem_nhds hp)] with i hi
  simp only [indicator,(condition_density μ E i).test,inv_mul_cancel_left₀ hi.ne']

lemma condition_jensen (hp : 0 < prob μ E) (z : Seq (Cols I)) :
    ⟪Ultra.image z,average h E⟫^2 ≤ second (condition μ E) x z := by
  apply le_of_tendsto_of_tendsto' ((condition_test h hp z).pow 2)
    ((condition_moments h hp).second_limit z)
  intro i
  simpa only [evaluation,mul_one,one_pow,Weights.mean_const] using
    Variation.cs (condition μ E i) (fun w => ⟪z.val i,x i w⟫) (fun _ => 1)


end Cells

end Subthree.Frob
