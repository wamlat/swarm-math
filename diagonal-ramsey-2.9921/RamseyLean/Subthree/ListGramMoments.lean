import Subthree.ListGramBounds

/-! A list gives a family of row vectors. Its self-match kernel is their Gram matrix. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Tensor Tensor.Rooted
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable {μ : ∀ i, Weights (W i)} {S : Lists W L n} {K J : Type}

def rowVec (R : Lists W L n) (i : ℕ) (x : W i) := vec (R.f i x)

lemma row_inner (R S : Lists W L n) (i : ℕ) (x y : W i) :
    ⟪R.rowVec i x,S.rowVec i y⟫ = R.matchKernel S i x y := by
  rw [entries]
  rfl

lemma row_cap (R : Lists W L n) (s : ℕ) :
    ∀ᶠ i in U, gramMoment (R.μ i) (R.rowVec i) (2*s) ≤ momentCap R.k (2*s) R.C := by
  filter_upwards [count_moments R R rfl (2*s)] with i hi
  rw [Loeb.draws,Wick.squared_mean _ (fun x y => R.matchKernel R i x y ^ (2*s))] at hi
  simpa only [gramMoment,Tensor.kernel,row_inner] using hi

lemma row_moments (R : Lists W L n) : HasMoments R.μ R.rowVec := by
  intro s
  refine ⟨momentCap R.k (2*s) R.C,?_⟩
  filter_upwards [R.row_cap s] with i hi
  rw [← power_square,abs_of_nonneg (sq_nonneg _),power_square]
  exact hi

lemma row_growth (R : Lists W L n) : Growth R.μ R.rowVec 2 := by
  obtain ⟨M,hm,hb⟩ := R.cap_growth
  refine ⟨M,hm,?_⟩
  filter_upwards [hb] with s hs
  exact (le_of_tendsto (R.row_moments s).converges (R.row_cap s)).trans hs

end Subthree.Frob.Lists
