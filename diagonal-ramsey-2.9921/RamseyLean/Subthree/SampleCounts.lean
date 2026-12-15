import Subthree.SampleVisible

/-! Any small partition gives a short conditional list. Uniform moments of the count pass directly to the paired row law. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}

lemma conditional_length [∀ i, DecidableEq (W i)] (R : Lists W L n) (P : Partition W n) :
    (R.conditioned P).shortLength := by
  obtain ⟨b,hb,hp⟩ := P.size_bound
  refine ⟨_,Rates.length_limit R.k R.C hb,?_⟩
  filter_upwards [R.valid,hp] with i hf hi
  have hk := hf.width
  have hc := hf.constant
  apply (length_cost hf (P.part i)).trans
  apply div_le_div_of_nonneg_right _ (speed_pos (by positivity : 0 < R.k*R.C)).le
  exact add_le_add_right (hi.trans (le_add_of_nonneg_right
    (div_nonneg (Rates.label_pos _ _) (Rates.penalty_pos _).le))) _

def matchKernel (R S : Lists W L n) (i : ℕ) := matchesAt (R.f i) (S.f i)

lemma count_moments (R S : Lists W L n) (h : S.μ = R.μ) (d : ℕ) :
    ∀ᶠ i in U, (Loeb.draws R.μ i).mean
      (fun w => R.matchKernel S i w.1 w.2 ^ d) ≤ momentCap R.k d S.C := by
  filter_upwards [R.valid,S.valid] with i hf hg
  rw [Loeb.draws,Wick.squared_mean _ (fun x y => R.matchKernel S i x y ^ d),Weights.avg_rows]
  rw [h] at hg
  exact Weights.mean_le _ fun x => hf.match_moment hg x d

lemma count_square (R S : Lists W L n) (h : S.μ = R.μ) :
    Loeb.Square (Loeb.draws R.μ) (fun i w => R.matchKernel S i w.1 w.2) := by
  refine ⟨momentCap R.k 2 S.C,?_⟩
  filter_upwards [count_moments R S h 2] with i hi
  rwa [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]

end Subthree.Frob.Lists
