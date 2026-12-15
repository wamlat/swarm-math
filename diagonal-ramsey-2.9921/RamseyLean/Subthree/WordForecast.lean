import Subthree.WordEvent

/-! Changing the observations on either side has vanishing mean squared cost for suitable predictions. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
open scoped Matrix.Norms.Frobenius
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  [∀ i, DecidableEq (W i)] {P Q : Partition W n}

variable [∀ i, DecidableEq (L i)]

lemma forecast_encode (R S : Lists W L n) (P Q : Partition W n) (i : ℕ) :
    (R.conditional S P Q).val i = encode (R.μ i) (S.μ i) (R.forecastKernel S P Q i) := by
  rw [conditional_value]
  exact congrArg _ (funext fun x => funext fun y => (forecast_eq R S P Q i x y).symm)

theorem forecast_error (hn : Tendsto n U atTop) (hp : R.Suitable P) (hq : S.Suitable Q)
    {P' Q' : Partition W n} (hp' : R.Suitable P') (hq' : S.Suitable Q') :
    Tendsto (fun i => Mixed.err (R.μ i) (S.μ i)
      (fun x y => R.forecastKernel S P Q i x y - R.forecastKernel S P' Q' i x y))
        U (𝓝 0) := by
  have he := ((image_eq _ _).mp ((uniqueness hp hq hp' hq').equal hn)).pow 2
  simpa only [forecast_encode,dist_eq_norm,← encode_sub,encode_norm,
    zero_pow (by decide : 2 ≠ 0)] using he

theorem forecast_error_pair (hn : Tendsto n U atTop) (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) {P' Q' : Partition W n} (hp' : R.Suitable P') (hq' : S.Suitable Q') :
    Tendsto (fun i => (Loeb.draws R.μ i).mean (fun w =>
      (R.forecastKernel S P Q i w.1 w.2 - R.forecastKernel S P' Q' i w.1 w.2)^2))
        U (𝓝 0) := by
  have he := forecast_error hn hp hq hp' hq'
  rw [h] at he
  apply he.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [Loeb.draws,Wick.squared_mean _ (fun x y =>
    (R.forecastKernel S P Q i x y - R.forecastKernel S P' Q' i x y)^2),Weights.avg_rows]
  rfl

end Subthree.Frob.Lists
