import Subthree.PrefixFollows

/-! Within the recorded range, convergence of each entry transfers the whole weighted sum of differences. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
  {V : Paths Ω} {f g : Field B q} {X Z : Point (Pair W) → ℕ → ℝ}

def extent (Y : Point (Pair W) → Ω) (H : Ω → History) (q : ℕ) (x : Point (Pair W)) :=
  (H (Y x) q).size

lemma Captures.gap (hc : Captures B Y H)
    (hf : Follows B q f (extent Y H q) X) (hg : Follows B q g (extent Y H q) Z)
    (d : ℕ) : Converges (draws μ) (rowGap B q d f g)
      (fun x => Prefix.gap d (extent Y H q x) (X x) (Z x)) := by
  filter_upwards [hf,hg,(hc q).exact_value] with x hx hz hs
  have ht := tendsto_finsetSum (range (extent Y H q x)) fun l hl =>
    ((hx l (mem_range.mp hl)).sub (hz l (mem_range.mp hl))).abs
  apply (ht.const_mul ((extent Y H q x:ℝ)^d)).congr'
  filter_upwards [hs] with i hi
  simp only [sampled,rowGap,Prefix.gap,hi,extent]

lemma Captures.gap_budget {M : ℝ} (hc : Captures B Y H)
    (hf : Follows B q f (extent Y H q) X) (hg : Follows B q g (extent Y H q) Z)
    (he : ∀ᶠ i in U, (draws μ i).mean (rowGap B q d f g i) ≤ M) :
    Integrable (fun x => Prefix.gap d (extent Y H q x) (X x) (Z x)) (pairLaw μ) ∧
      (∫ x, Prefix.gap d (extent Y H q x) (X x) (Z x) ∂pairLaw μ) ≤ 2*M := by
  have hh : ∀ᶠ i in U, (draws μ i).mean (fun w => |rowGap B q d f g i w|) ≤ M := by
    filter_upwards [he] with i hi
    simpa only [rowGap,abs_of_nonneg (gap_nn _ _ _ _)] using! hi
  exact ⟨(hc.gap hf hg d).integrable hh,(hc.gap hf hg d).budget hh⟩

end Subthree.Frob.Prefix
