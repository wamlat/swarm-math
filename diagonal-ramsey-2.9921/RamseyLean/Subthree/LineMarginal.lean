import Subthree.LineBatch

/-! Picking one draw from each batch produces a product sample. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma pick_marginal (p : Weights A) (q : Fin d → Fin t) (g : (Fin d → A) → ℝ) :
    (batches d t p).mean (fun x => g (pick x q)) = (draws d p).mean g := by
  let δ (a b : A) : ℝ := if a = b then 1 else 0
  have he (x : Fin d → A) :
      g x = ∑ b : Fin d → A, (∏ i, δ (x i) (b i)) * g b := by
    rw [sum_eq_single x]
    · simp [δ]
    · intro b _ hb
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hb)
      rw [prod_eq_zero (mem_univ i) (by simp [δ,hi]),zero_mul]
    · simp
  have hp (b : A) : p.mean (fun a => δ a b) = p.mass b := by
    simp [δ,Weights.mean]
  have hm (b : Fin d → A) : (batches d t p).mean (fun x =>
      ∏ i, δ (pick x q i) (b i)) = (draws d p).mass b := by
    unfold batches pick
    rw [Coupling.draws_prod (draws t p) d (fun i v => δ (v (q i)) (b i))]
    simp only [fun i => Coupling.draws_coordinate p (fun a => δ a (b i)) (q i),hp]
    rfl
  simp_rw [fun x => he (pick x q)]
  rw [Coupling.mean_sum _ _ (fun b x => (∏ i, δ (pick x q i) (b i)) * g b)]
  simp only [Weights.mean_right,hm]
  rfl

end Subthree.Labels
