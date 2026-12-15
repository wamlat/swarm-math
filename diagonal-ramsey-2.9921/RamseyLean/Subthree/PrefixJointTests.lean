import Subthree.GroupMixedCumulants

/-! All joint moment tests at every prefix can be included among the original countable partition requirements. -/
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

variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type} [Countable J]
  {X Z : Side μ I J} {G : J → Ω → ℝ}

abbrev JointWords (J : Type) := Σ r : ℕ, Lists.StageWords (Mark r) J

def jointTest (B : Input μ n) (X Z : Side μ I J) (w : JointWords J) : TestArray μ :=
  Lists.stageTests (R := lists B w.1 true) (S := lists B w.1 false) rfl
    (Lists.kind (order B w.1) (markOf B w.1)) X Z w.2

def JointReady (B : Input μ n) (X Z : Side μ I J) (p : ℕ → Level W) :=
  ∀ w, (jointTest B X Z w).ready p

theorem Captures.thin (h : Captures B Y H) (hn : Tendsto n U atTop)
    (hp : Monotone p) (ht : JointReady B X Z p) (hx : Reads X Z Y G)
    (hg : ∀ j, Tensor.Growth μ (Tensor.component X.X j) 1) :
    ∀ᵐ u ∂typesLaw μ p, ∀ r,
      Bias.Thin (kernel μ p Y u) (Bias.together (counts H r) G) Bias.kind := by
  apply ae_all_iff.mpr
  intro r
  exact Lists.group_thin (R := lists B r true) (S := lists B r false) (Y := Y) (H := G)
    (X := X) (Z := Z) (D := counts H r) (z := order B r)
    (tag := markOf B r) (binary B r true) (binary B r false) rfl hn hp
    (fun w => ht ⟨r,w⟩) hx hg (h.count r)

end Subthree.Frob.Prefix
