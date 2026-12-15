import Subthree.CoarseFiniteLimit

/-! Stabilization along a nested hierarchy with the graph limit taken after both levels are fixed. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {T : Event W} {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Localize (productRows product_kernel)
variable {E : Event W} {M N : ℝ} {h : HasMoments μ x}

def parent {P Q : Level W} (h : Q.Finer P) := Classical.choose h

omit [∀ i, Fintype (W i)] in
lemma parent_tag {P Q : Level W} (h : Q.Finer P) (i : ℕ) (w : W i) :
    parent h (Q.tag i w) = P.tag i w := Classical.choose_spec h i w

def changeEnergy (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (K i))
    {P Q : Level W} (h : Q.Finer P) (i : ℕ) :=
  (finiteSplit μ Q i).law.mean fun a =>
    ‖(finiteSplit μ P i).barycenter (x i) (parent h a) -
     (finiteSplit μ Q i).barycenter (x i) a‖^2

theorem energy_stable (hu : Uniform h M) (hn : ∀ {k l}, k ≤ l → (L l).Finer (L k))
    (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ l, ∀ hkl : k ≤ l, ∀ᶠ i in U, changeEnergy μ x (hn hkl) i < ε := by
  let u := fun l => (L l).energy h
  have hb : BddAbove (Set.range u) := ⟨M^2,by
    rintro _ ⟨l,rfl⟩
    exact (L l).energy_le hu⟩
  obtain ⟨k,hk⟩ := exists_lt_of_lt_ciSup (f := u) (sub_lt_self _ he)
  filter_upwards [eventually_ge_atTop k] with m hm l hl
  have hml : u l - u m < ε := by
    have hkm : u k ≤ u m := (hn hm).mono h
    linarith only [hkm,hk,le_ciSup hb l]
  filter_upwards [((energy_limit h (L l)).sub (energy_limit h (L m))).eventually
    (gt_mem_nhds hml)] with i hi
  unfold changeEnergy
  rw [Split.gain _ _ _ (parent_tag (hn hl) i)]
  exact hi

end Subthree.Frob.Residual.Retain
