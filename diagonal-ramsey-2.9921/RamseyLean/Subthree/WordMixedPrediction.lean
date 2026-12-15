import Subthree.WordMixedEvents

/-! The unrestricted sum on a common refinement converges to the product of the separate predictions. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}
variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]
  {P Q : Partition W n}
variable {A : Fin d → ∀ i, Set (L i)} {T V : Fin d → Partition W n}
  {J : Fin d → Loeb.Point (Loeb.Pair W) → ℝ}

omit [∀ i, Nonempty (W i)] [∀ i, DecidableEq (L i)] in
lemma prediction_prod (R S : Lists W L n) (P Q : Partition W n)
    (A : Fin d → ∀ i, Set (L i)) (i : ℕ) (x y : W i) :
    (R.conditioned P).fullWords (S.conditioned Q) A i x y =
      ∏ j, (R.onlyClass (A j)).forecastKernel S P Q i x y := by
  rw [fullWords,selected_prod]
  apply prod_congr rfl
  intro j _
  simp only [forecastKernel,matchKernel,conditioned,onlyClass,estimate_class]

theorem forecast_product (hn : Tendsto n U atTop)
    (hp : ∀ j, (R.onlyClass (A j)).Suitable (T j)) (hq : ∀ j, S.Suitable (V j))
    (h : S.μ = R.μ) (hf : ∀ j, Loeb.Converges (Loeb.draws R.μ)
      (paired ((R.onlyClass (A j)).forecastKernel S (T j) (V j))) (J j))
    (ht : ∀ j, P.Finer (T j)) (hv : ∀ j, Q.Finer (V j)) :
    Loeb.Converges (Loeb.draws R.μ)
      (paired ((R.conditioned P).fullWords (S.conditioned Q) A)) (fun x => ∏ j, J j x) := by
  have he (j) : Loeb.Converges (Loeb.draws R.μ)
      (paired ((R.onlyClass (A j)).forecastKernel S P Q)) (J j) :=
    forecast_transfer hn (hp j) (hq j) h (hf j) ((hp j).finer (ht j)) ((hq j).finer (hv j))
  filter_upwards [ae_all_iff.mpr he] with x hx
  unfold Loeb.sampled
  simp only [paired,prediction_prod]
  exact tendsto_finsetProd (f := fun j => Loeb.sampled
    (paired ((R.onlyClass (A j)).forecastKernel S P Q)) x)
    (a := fun j => J j x) univ fun j _ => hx j

end Subthree.Frob.Lists
