import Subthree.PrefixCount

/-! Prepare countably many row partitions once, for all mark lengths and every larger joint observation. -/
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

abbrev Tests := Σ r : ℕ, Mark r × ℕ × ℕ

def Ready (B : Input μ n) (p : ℕ → Level W) :=
  ∀ r (a : Mark r), Lists.TestReady (lists B r true) (lists B r false)
    (Lists.kind (order B r) (markOf B r) a) p

theorem prepare (B : Input μ n) (hn : Tendsto n U atTop) :
    ∃ q : Tests → Level W, ∀ p : ℕ → Level W,
      (∀ k, ∀ᶠ m in atTop, q k ≤ p m) → Ready B p := by
  choose q hq using fun r => Lists.prepare_groups (lists B r true) (lists B r false) rfl hn
    (order B r) (markOf B r)
  exact ⟨fun k => q k.1 k.2,fun p hp r => hq r p (fun j => hp ⟨r,j⟩)⟩

def counts (H : Ω → History) (r : ℕ) (a : Mark r) (ω : Ω) := (H ω r).count a

theorem Captures.factorials (h : Captures B Y H) (hn : Tendsto n U atTop)
    (hp : Ready B p) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ x ∂typesLaw μ p, ∀ r, Poisson.FactorialLaw (kernel μ p Y x) (counts H r) := by
  apply ae_all_iff.mpr
  intro r
  have hh := Lists.group_law (Y := Y) (N := counts H r) (z := order B r) (tag := markOf B r)
    (binary B r true) (binary B r false) rfl hn hm hy (hp r) (h.count r)
  exact hh

theorem Captures.poisson (h : Captures B Y H) (hn : Tendsto n U atTop)
    (hp : Ready B p) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ x ∂typesLaw μ p, ∀ r, Poisson.IndependentCounts (kernel μ p Y x) (counts H r) :=
  (h.factorials hn hp hm hy).mono fun _ hx r => (hx r).poisson

end Subthree.Frob.Prefix
