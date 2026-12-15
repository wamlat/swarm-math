import Subthree.OperatorBall

/-! Trace norm bounds in dual form. Test against every matrix in
the operator norm ball, with no restriction on Frobenius norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def TraceAt (A : Matrix I J ℝ) (c e : ℝ) := ∀ X, Op X c → |⟪A,X⟫| ≤ e

lemma TraceAt.scale {A : Matrix I J ℝ} {c e : ℝ} (h : TraceAt A c e) {b : ℝ} (hb : 0 < b) :
    TraceAt A (b*c) (b*e) := by
  intro X hx
  have hx' : Op (b⁻¹ • X) c := by
    intro K _ Y
    have hh := Op.smul hx b⁻¹ Y
    rwa [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel_left₀ hb.ne'] at hh
  have hh := h _ hx'
  rwa [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb] at hh

lemma TraceAt.add {A B : Matrix I J ℝ} {c e f : ℝ} (ha : TraceAt A c e)
    (hb : TraceAt B c f) : TraceAt (A+B) c (e+f) := by
  intro X hx
  rw [inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add (ha _ hx) (hb _ hx))

lemma TraceAt.transpose {A : Matrix I J ℝ} {c e : ℝ} (hc : 0 ≤ c) (ha : TraceAt A c e) :
    TraceAt Aᵀ c e := by
  intro X hx
  have he := ha Xᵀ (Op.transpose hx hc)
  rwa [← inner_transpose,Matrix.transpose_transpose] at he

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

def TraceSmall (n : ℕ → ℕ) (x : ∀ i, Mats I J i) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, TraceAt (x i) (1/(n i:ℝ)) ε

lemma TraceSmall.pairing {x y : ∀ i, Mats I J i} {c : ℝ}
    (hx : TraceSmall n x) (hc : 0 ≤ c) (hy : ∀ᶠ i in U, Op (y i) (c/(n i:ℝ))) :
    Tendsto (fun i => ⟪x i,y i⟫) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hb : 0 < c+1 := by positivity
  filter_upwards [hx (ε/2/(c+1)) (by positivity),hy] with i hi hj
  rw [Real.dist_eq,sub_zero]
  have h := hi.scale hb
  rw [mul_div_cancel₀ _ hb.ne',← mul_div_assoc,mul_one] at h
  exact (h _ (Op.weaken hj (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))).trans_lt
    (half_lt_self he)

lemma TraceSmall.orthogonal {x : Seq (Mats I J)} (hx : TraceSmall n x.val) :
    project n (image x) = 0 := by
  apply project_zero
  rintro _ ⟨c,hc,y,rfl,hy⟩
  rw [real_inner_comm]
  exact tendsto_nhds_unique (image_inner x y) (hx.pairing hc hy)

end Subthree.Frob
