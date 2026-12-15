import Subthree.RunLossBound

/-! In any increasing sequence of deleted sets the score changes by arbitrarily little in mean square over matches after sufficiently many stages. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}

theorem hit_cauchy (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool)
    (D : ℕ → ∀ i, A i → Finset (R.Col i)) (hd : ∀ i l, Monotone fun k => D k i l)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m ≥ k, ∀ᶠ i in U, R.hitMean T S (fun i l v w =>
      (R.positionScore j (D m) i l v w - R.positionScore j (D k) i l v w)^2) i < ε := by
  let F := fun k => Ultra.limit (R.lossBudget T S j (D k))
  have ht (k) : Tendsto (R.lossBudget T S j (D k)) U (𝓝 (F k)) :=
    (loss_budget_bound h g j (D k)).converges
  have hm : Monotone F := fun k m hkm => le_of_tendsto_of_tendsto (ht k) (ht m)
    (loss_budget_mono T S j (fun i l => hd i l hkm))
  have hb : BddAbove (Set.range F) := by
    refine ⟨Ultra.limit (R.lossBudget T S j (fun _ _ => univ)),?_⟩
    rintro _ ⟨k,rfl⟩
    exact le_of_tendsto_of_tendsto (ht k) (loss_budget_full h g j).converges
      (loss_budget_mono T S j (fun _ _ => subset_univ _))
  have hh := (tendsto_atTop_ciSup hm hb).const_sub (⨆ k, F k)
  rw [sub_self] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with k hk
  intro m hkm
  have hi : F m - F k < ε := lt_of_le_of_lt (sub_le_sub (le_ciSup hb m) (le_refl (F k))) hk
  filter_upwards [hit_increment (a := D k) (b := D m) T S j (fun i l => hd i l hkm),
    ((ht m).sub (ht k)).eventually (gt_mem_nhds hi)] with i h1 h2
  exact h1.trans_lt h2

end Subthree.Run
