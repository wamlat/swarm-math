import Subthree.LeafFourth

/-! Use independent isometric inclusions on the two inputs of a node. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [DecidableEq H] [Nonempty H] {E : I ↪ H} {F : J ↪ H}
  {v : W → Vec J} {u₀ : W → Vec K} {C₀ : ℝ} {G : ℕ → ℝ}

def args (E : I ↪ H) (F : J ↪ H) (x : W → Vec I) (y : W → Vec J) :=
  pair (padRows E x) (padRows F y)

def padded (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (E : J ↪ H) (F : K ↪ H) := node μ n x (args E F y z)

lemma padded_branch (h : ThreeOps μ n x y z b) (E : J ↪ H) (F : K ↪ H) :
    Branch (padded μ n x y z E F) b :=
  node_branch (h.pad E F)

omit [Nonempty H] in
lemma padded_eval (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (E : J ↪ H) (F : K ↪ H)
    (v : W → Vec J) (u : W → Vec K) (i : W) :
    evaluate (padded μ n x y z E F) (args E F v u) i =
      act (form μ n x y z) (v i) (u i) := by
  rw [padded,node,leaf_evaluate]
  change act (form μ n x (padRows E y) (padRows F z)) (padRows E v i) (padRows F u i) = _
  rw [act_pad,pad_read,pad_read]

omit [Nonempty H] in
lemma padded_quartic (μ : Weights W) (n : ℝ) (x w : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (E : I ↪ H) (F : K ↪ H) :
    quartic μ (fun i => sectionMat μ n (padRows E x) y (padRows F z) (padRows E w i)) =
      strength μ (family μ n x y z) w := by
  simp only [section_pad,pad_read,quartic_pad,section_strength]

end Fork

end Localize

end Residual

end Subthree.Frob
