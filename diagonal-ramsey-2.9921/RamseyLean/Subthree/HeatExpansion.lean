import Subthree.HeatConvolution

/-! A class of undamped transforms closed under positive linear
combinations. Its Gaussian regularizations have the required order. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def Expansion (A : ℝ → ℂ) : Prop :=
  ∃ (m c : ℝ) (B : ℝ → ℝ), 0 ≤ m ∧ Tail B ∧
    ∀ u, A u = (c:ℂ) - (m:ℂ)*freq u + encode B u

variable {A E : ℝ → ℂ} {B C : ℝ → ℝ}

lemma encode_meas (hb : Integrable B) (u : ℝ) :
    Integrable (fun y => (B y:ℂ) * oscillation (-y) u) := by
  have he : Integrable (fun y => (B y:ℂ)) := hb.ofReal
  have hc : Continuous (fun y => oscillation (-y) u) := by unfold oscillation; fun_prop
  apply he.norm.mono' (he.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by simp [osc_norm]

lemma encode_add (hb : Integrable B) (hc : Integrable C) (u : ℝ) :
    encode (fun x => B x + C x) u = encode B u + encode C u := by
  simp only [encode,Complex.ofReal_add,add_mul]
  exact integral_add (encode_meas hb u) (encode_meas hc u)

lemma encode_mul (c : ℝ) (B : ℝ → ℝ) (u : ℝ) :
    encode (fun x => c * B x) u = (c:ℂ)*encode B u := by
  simp only [encode,Complex.ofReal_mul,mul_assoc,integral_const_mul]

lemma Expansion.add (h : Expansion A) (e : Expansion E) : Expansion (fun u => A u + E u) := by
  obtain ⟨m,c,B,hm,hb,ha⟩ := h
  obtain ⟨n,d,C,hn,hc,he⟩ := e
  refine ⟨m+n,c+d,_,add_nonneg hm hn,hb.add hc,?_⟩
  intro u
  simp only [ha,he,encode_add hb.int hc.int,Complex.ofReal_add]
  ring

lemma Expansion.mul (h : Expansion A) {a : ℝ} (hp : 0 ≤ a) :
    Expansion (fun u => (a:ℂ)*A u) := by
  obtain ⟨m,c,B,hm,hb,ha⟩ := h
  refine ⟨a*m,a*c,_,mul_nonneg hp hm,hb.mul hp,?_⟩
  intro u
  simp only [ha,encode_mul,Complex.ofReal_mul]
  ring

theorem Expansion.good (h : Expansion A) {D : ℝ} (hd : 0 < D) :
    Good (fun u => damper D u * A u) := by
  obtain ⟨m,c,B,hm,hb,ha⟩ := h
  have he : (fun u => damper D u * A u) =
      (fun u => ((-m:ℝ):ℂ)*(damper D u * freq u) + (c:ℂ)*damper D u +
        damper D u * encode B u) := by
    funext u
    rw [ha,Complex.ofReal_neg]
    ring
  have hi := (damp_linear hd).const_mul ((-m:ℝ):ℂ)
  have hj := (damp_int hd).const_mul (c:ℂ)
  have hk := encode_int hd hb.int
  rw [he]
  apply good_of_heat (c := c) ((hi.add hj).add hk) hd (div_nonneg hm (by positivity : 0 ≤ 2*D)) hb
  intro x
  erw [read_add (hi.add hj) hk,read_add hi hj,read_mul,read_mul,damp_first hd,
    damp_read hd,encode_read hd hb.int]
  ring


end Inverse

end Subthree.Marginal.Extreme
