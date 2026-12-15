import Subthree.RootedStrongFormula

/-! One nested sequence can meet countably many eventual requirements, even after further refinement. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}

variable {ι : Type} [Countable ι]

omit [∀ i, Fintype (W i)] in
lemma scheduled (V : ι → Level W → Prop) (h : ∀ j, ∀ᶠ P in atTop, V j P) :
    ∃ p : ℕ → Level W, Monotone p ∧ ∀ j, ∀ᶠ n in atTop, ∀ P ≥ p n, V j P := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  have hv (n : ℕ) : ∀ᶠ P in atTop, ∀ j, f j ≤ n → V j P :=
    (eventually_all_finite ((Set.finite_Iic n).preimage hf.injOn)
      (p := V)).mpr fun j _ => h j
  choose q hq using fun n => eventually_atTop.mp (hv n)
  obtain ⟨L⟩ := (inferInstance : Nonempty (Level W))
  refine ⟨L.refine q,fun _ _ hk => L.refine_nested q hk,?_⟩
  intro j
  filter_upwards [eventually_ge_atTop (f j)] with n hn
  intro P hp
  have ht : q n ≤ L.refine q n := by
    cases n <;> rw [Level.refine] <;> exact Level.right _ _
  exact hq n P (ht.trans hp) j hn

end Subthree.Frob.Tensor.Rooted
