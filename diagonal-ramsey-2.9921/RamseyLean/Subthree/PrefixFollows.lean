import Subthree.PrefixReadSum

/-! Simultaneous convergence of a field at every ordinal within a fixed prefix. -/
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

def Follows (B : Input μ n) (q : ℕ) (f : Field B q)
    (t : Point (Pair W) → ℕ) (X : Point (Pair W) → ℕ → ℝ) :=
  ∀ᵐ x ∂pairLaw μ, ∀ l < t x, Tendsto (sampled (readAt B q f l) x) U (𝓝 (X x l))

def fieldLimit (B : Input μ n) (q : ℕ) (f : Field B q) (x : Point (Pair W)) (l : ℕ) :=
  Loeb.value (readAt B q f l) x

lemma follows_bounded {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ᶠ i in U, ∀ a w v, |f i a w v| ≤ M)
    (t : Point (Pair W) → ℕ) : Follows B q f t (fieldLimit B q f) := by
  have hc (l : ℕ) : Converges (draws μ) (readAt B q f l) (Loeb.value (readAt B q f l)) := by
    apply converges_first (C := M)
    filter_upwards [hf] with i hi using Weights.mean_le _ (read_bound f hm hi l)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact fun l _ => hx l

end Subthree.Frob.Prefix
