import Subthree.SmoothLimit

/-! Reduction from countable spectra to the two segments. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {r s : Range} {F : ℕ → Objective} {G : Objective}
  {ν η : Measure ℝ} {d : Spectrum ν} {e : Spectrum η}

def Calculus (r s : Range) (F : ℕ → Objective) (G : Objective) :=
  Stable r s F G ∧ ∀ n, Regular (F n) r s (n+4) (n+4)

lemma truncate_conv (h : Valid r d) :
    Converges r (fun j => act (truncate d (j+3))) (spectral d) := by
  intro f hf
  exact (approximation d h f hf).comp (tendsto_add_atTop_nat 3)

theorem spectral_extreme (h : Calculus r s F G) (hd : Valid r d) (he : Valid s e) :
    ∃ a b, Reduced r a ∧ Reduced s b ∧ G a b ≤ G (spectral d) (spectral e) := by
  have ht := h.1 id tendsto_id _ _ _ _ (fun j => control_act (trunc_allowed d hd (j+3)))
    (fun j => control_act (trunc_allowed e he (j+3))) (truncate_conv hd) (truncate_conv he)
  apply limit_extreme (hd.1.1.trans hd.1.2) (he.1.1.trans he.1.2) h.1 _ ht
  intro j
  exact finite_extreme (h.2 j) (by omega) (by omega)
    (trunc_allowed d hd (j+3)) (trunc_allowed e he (j+3))

def Floor (r s : Range) (G : Objective) (z : ℝ) :=
  ∀ a b c, Segment r a b c → ∀ x y w, Segment s x y w → z < G (two a b c) (two x y w)

theorem Calculus.lower {z : ℝ} (h : Calculus r s F G) (hd : Valid r d) (he : Valid s e)
    (hb : Floor r s G z) : z < G (spectral d) (spectral e) := by
  obtain ⟨_,_,⟨a,b,c,hc,rfl⟩,⟨u,v,w,hw,rfl⟩,hu⟩ := spectral_extreme h hd he
  exact (hb a b c hc u v w hw).trans_le hu

end Subthree.Marginal.Extreme
