import Subthree.UniformRetention

/-! A diagonal choice turns little-o retention into a positive uniform radius for each tolerance. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Trim
open Retain Slots
open scoped Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable [∀ i, Nonempty (I i)] {S T : Finset A} {z y m : Seq (Tensor.Slots A I)}
  {H₀ ξ τ : ℝ}

lemma light_series (h : Light n 1 (labels S) z) (hn : Tendsto n U atTop)
    (he : 0 < ε) {k : ℕ → ℕ} (hk : Tendsto k U atTop) :
    ∀ᶠ i in U, Small S (z.val i) ((n i:ℝ)/(k i+1)) ε := by
  apply uniform_retention _ (fun i => by positivity) he
  intro J _ X hx
  apply left_test_limit X
  apply Light.turn h
  have hs : Tendsto (fun i => (k i:ℝ)+1) U atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hk)
  have ht := hs.const_div_atTop 1
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
  rw [Retain.Test.flip,Matrix.frobenius_norm_transpose,pow_one]
  exact (div_le_div_of_nonneg_right (hx i) hp.le).trans_eq
    (show _ = 1/((k i:ℝ)+1) by field_simp)

lemma light_uniform (h : Light n 1 (labels S) z) (hn : Tendsto n U atTop)
    (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, Small S (z.val i) ((n i:ℝ)/a) ε := by
  by_contra hh
  have hu (l : ℕ) : ∀ᶠ i in U, ¬Small S (z.val i) ((n i:ℝ)/(l+1)) ε := by
    rw [← Ultrafilter.frequently_iff_eventually,Filter.Frequently]
    simp only [not_not]
    exact fun hf => hh ⟨(l:ℝ)+1,by positivity,hf⟩
  obtain ⟨k,hk,_,ht⟩ := Ultra.select _ hu
  exact ((ht.and (light_series h hn he hk)).exists.elim fun _ hi => hi.1 hi.2)

end Trim

end Residual

end Subthree.Frob
