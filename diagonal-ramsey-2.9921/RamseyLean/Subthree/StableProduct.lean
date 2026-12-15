import Subthree.StableApprox

/-! Products admitting uniform approximations to both coefficient
Gram matrices belong to the projected subspace. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

def gram (T : ∀ i, Mats I J i) (i : ℕ) : Mats J J i := (T i)ᵀ * T i

def product (T : ∀ i, Mats I J i) (S : ∀ i, Mats K J i) (i : ℕ) : Mats I K i := T i * (S i)ᵀ

variable {T : ∀ i, Mats I J i} {S : ∀ i, Mats K J i}

lemma controlled_product (ht : Controlled (gram T)) (hs : Controlled (gram S)) :
    Controlled (product T S) := by
  obtain ⟨a,ha⟩ := ht.bound
  obtain ⟨b,hb⟩ := hs.bound
  apply Controlled.of_bound (C := √(a*b))
  filter_upwards [ha,hb] with i hi hj
  apply Real.le_sqrt_of_sq_le
  exact (cross_bound _ _).trans (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))

lemma sqrt_mul_scale {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    √(2*(a/t)) * √(2*(b/t)) = √(2*a) * √(2*b) / t := by
  rw [← mul_div_assoc,← mul_div_assoc,Real.sqrt_div (by positivity),Real.sqrt_div' _ ht,
    div_mul_div_comm,Real.mul_self_sqrt ht]

theorem approximate_product (ht : Controlled (gram T)) (hs : Controlled (gram S))
    (ha : Approximable n (gram T)) (hb : Approximable n (gram S)) :
    Approximable n (product T S) := by
  obtain ⟨a,hu⟩ := ht.bound
  obtain ⟨b,hv⟩ := hs.bound
  have h₁ := (norm_nonneg _).trans hu.exists.choose_spec
  have h₂ := (norm_nonneg _).trans hv.exists.choose_spec
  intro ε he
  let δ := ε^2/(4*(a+b+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,hf⟩ := ha _ hd
  obtain ⟨d,hd',hg⟩ := hb _ hd
  refine ⟨√(2*c)*√(2*d),by positivity,?_⟩
  filter_upwards [hu,hv,hf,hg] with i hi hj hfi hgi
  obtain ⟨F,hF,heF⟩ := hfi
  obtain ⟨G,hG,heG⟩ := hgi
  obtain ⟨V,hV,hE⟩ := clip_product (T i) (S i) (by positivity) (by positivity) hF hG
  rw [sqrt_mul_scale hc (by positivity)] at hV
  refine ⟨V,hV,le_of_sq_le_sq (hE.trans ?_) he.le⟩
  calc
    _ ≤ 4 * (δ*b + a*δ) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul heF hj (norm_nonneg _) hd.le)
        (mul_le_mul hi heG (norm_nonneg _) h₁)) (by norm_num)
    _ ≤ δ * (4*(a+b+1)) := by linarith only [hd]
    _ = ε^2 := div_mul_cancel₀ _ (by positivity)

theorem fixed_product (ht : Controlled (gram T)) (hs : Controlled (gram S))
    (ha : Approximable n (gram T)) (hb : Approximable n (gram S)) :
    let v := image (Ultra.Seq.mk _ (controlled_product ht hs))
    project n v = v :=
  (fixed_iff _).mpr (approximate_product ht hs ha hb)

end Subthree.Frob
