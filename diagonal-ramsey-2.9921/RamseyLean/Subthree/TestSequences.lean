import Subthree.LimitedProducts

/-! Contractions of varying size and the Frobenius norm criterion for a small effective rank. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

structure Test (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] where
  val : ∀ i, Mats I J i
  bound : ∀ᶠ i in U, Op (val i) 1

def Test.flip (X : Test I J) : Test J I :=
  ⟨fun i => (X.val i)ᵀ,X.bound.mono fun _ hi => Op.transpose hi zero_le_one⟩

def Test.comp (X : Test I J) (Y : Test J K) : Test I K :=
  ⟨fun i => X.val i * Y.val i,(X.bound.and Y.bound).mono
    fun _ hi => Op.compose_one hi.1 hi.2⟩

def Thin (n : ℕ → ℕ) (k : ℕ) (X : Test I J) :=
  Tendsto (fun i => ‖X.val i‖/(n i:ℝ)^k) U (𝓝 0)

variable {X : Test I J} {Y : Test J K} {r : ℕ}

lemma Thin.flip (h : Thin n r X) : Thin n r X.flip :=
  h.congr' (Eventually.of_forall fun i => by simp only [Test.flip,Matrix.frobenius_norm_transpose])

lemma Thin.left (h : Thin n r X) (Y : Test J K) : Thin n r (X.comp Y) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ h
  filter_upwards [Y.bound] with i hi
  exact div_le_div_of_nonneg_right ((Op.right hi zero_le_one (X.val i)).trans_eq
    (one_mul _)) (by positivity)

lemma Thin.right (h : Thin n r Y) (X : Test I J) : Thin n r (X.comp Y) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ h
  filter_upwards [X.bound] with i hi
  exact div_le_div_of_nonneg_right ((hi (Y.val i)).trans_eq (one_mul _)) (by positivity)

end Retain

end Residual

end Subthree.Frob
