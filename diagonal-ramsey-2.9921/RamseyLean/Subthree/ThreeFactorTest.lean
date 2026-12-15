import Subthree.SingletonTestLimit

/-! View the tested full moment as a three-factor form. Its small second-power tests vanish by the ordinary rank estimate. -/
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
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping
open Localize.Fork (joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {h : Regime μ x n d b a c} {g : B ⊕ C ≃ A} {z : Seq (Slots A I)} {f : Mask W}
  {P T : Test (Arr C I) (Arr C I)} {r : ℕ}

open Localize (form)
open Coupling

abbrev input (x : ∀ i, W i → Vec (I i)) (f : Mask W) (T : Test (Arr C I) (Arr C I)) (i : ℕ) :=
  compressed (x i) (T.val i) (f.f i)

abbrev threeForm (D : Type) [Fintype D]
    (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (f : Mask W) (T : Test (Arr C I) (Arr C I)) (i : ℕ) :=
  form (μ i) 1 (copiesOf D (x i)) (copiesOf Unit (x i)) (input x f T i)

omit [DecidableEq D] in
lemma spread_tested (h : Regime μ x n d b a c) (g : B ⊕ C ≃ A)
    (f : Mask W) (T : Test (Arr C I) (Arr C I)) (e : D ⊕ Unit ≃ B) (i : ℕ) :
    spread e (mat g (testedMoment h g f T) i) = threeForm D μ x f T i := by
  rw [mat,testedMoment,compressed_moment h g f T i,spread_form]

lemma EqualCase.three_light (w : EqualCase h g z f P T) (e : D ⊕ Unit ≃ B) :
    MatrixLight n 2 (threeForm D μ x f T) := by
  have hd : 2 ≤ Fintype.card D := by
    have hh := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_unit] at hh
    have := w.high
    omega
  intro _ _ X hx
  apply (w.ordinary e (by omega) (by simp) X (hx.mono h.grows hd)).congr'
  filter_upwards with i
  rw [spread_tested h g f T e i]

end Retain

end Residual

end Subthree.Frob
