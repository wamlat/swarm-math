import Subthree.CountSeries

/-! A countable choice of row levels makes every forecast used by the approximation visible. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
open Tensor.Rooted
variable [StandardBorelSpace Ω] [Nonempty Ω] {p : ℕ → Level W}
  [∀ i, DecidableEq (W i)]
variable {D : Series μ n} {V : Paths Ω}

def CountTerm.Seen (T : CountTerm μ n) (p : ℕ → Level W) :=
  ∃ g : Types p → ℝ, Measurable g ∧
    Converges (draws μ) (Lists.paired (T.left.forecastKernel T.right T.part T.part))
      (fun x => g (Loeb.project p x))

lemma CountTerm.levels (T : CountTerm μ n) (hn : Tendsto n U atTop) :
    ∃ q : ℕ → Level W, ∀ p : ℕ → Level W, (∀ k, ∀ᶠ m in atTop, q k ≤ p m) → T.Seen p := by
  have he := Lists.forecast_visible T.left T.right T.part T.part hn T.same
  rw [show T.left.μ = μ from T.data.law true] at he
  exact he

def Series.Seen (D : Series μ n) (p : ℕ → Level W) := ∀ a, (D.term a).Seen p

theorem Series.levels (D : Series μ n) (hn : Tendsto n U atTop) :
    ∃ q : Tests ⊕ (D.Index × ℕ) → Level W, ∀ p : ℕ → Level W,
      (∀ k, ∀ᶠ m in atTop, q k ≤ p m) → Ready (D.source hn) p ∧ D.Seen p := by
  obtain ⟨q,hq⟩ := prepare (D.source hn) hn
  choose t ht using fun a => (D.term a).levels hn
  exact ⟨Sum.elim q (fun a => t a.1 a.2),fun p hp =>
    ⟨hq p (fun k => hp (.inl k)),fun a => ht a p (fun i => hp (.inr (a,i)))⟩⟩

end Subthree.Frob.Prefix
