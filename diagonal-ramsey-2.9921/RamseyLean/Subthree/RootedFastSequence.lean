import Subthree.RootedCommonSequence

/-! A summable rate on a countable family, preserved by further observations. -/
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

variable {ι κ : Type} [Countable ι] [Countable κ]

omit [∀ i, Fintype (W i)] in
theorem fast_sequence (V : ι → Level W → ℝ) (h : ∀ j, Tendsto (V j) atTop (𝓝 0))
    (q : κ → Level W) :
    ∃ p : ℕ → Level W, Monotone p ∧
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      ∀ s : ℕ → Level W, (∀ᶠ n in atTop, p n ≤ s n) →
        ∀ j, Summable (fun n => V j (s n)) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat κ
  have hu (n : ℕ) : ∀ᶠ P in atTop,
      (∀ i, f i ≤ n → ‖V i P‖ < (1/2:ℝ)^n) ∧ (∀ k, g k ≤ n → q k ≤ P) := by
    apply Eventually.and
    · apply (eventually_all_finite ((Set.finite_Iic n).preimage hf.injOn)
        (p := fun i P => ‖V i P‖ < (1/2:ℝ)^n)).mpr
      intro i _
      exact (tendsto_zero_iff_norm_tendsto_zero.mp (h i)).eventually (gt_mem_nhds (by positivity))
    exact (eventually_all_finite ((Set.finite_Iic n).preimage hg.injOn)
      (p := fun k P => q k ≤ P)).mpr fun k _ => eventually_ge_atTop (q k)
  choose r hr using fun n => eventually_atTop.mp (hu n)
  obtain ⟨L⟩ := (inferInstance : Nonempty (Level W))
  let p := L.refine r
  have hp (n) : r n ≤ p n := by
    unfold p
    cases n <;> rw [Level.refine] <;> exact Level.right _ _
  refine ⟨p,fun _ _ hk => L.refine_nested r hk,?_,?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop (g k)] with n hn
    exact (hr n _ (hp n)).2 k hn
  intro s hs i
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hs,eventually_ge_atTop (f i)] with n hn hi
  exact ((hr n _ ((hp n).trans hn)).1 i hi).le

end Subthree.Frob.Tensor.Rooted
