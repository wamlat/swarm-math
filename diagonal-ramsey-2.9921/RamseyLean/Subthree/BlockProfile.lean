import Subthree.BlockGain
import Subthree.Replacement

/-! Realize the entire augmented profile. The appended coordinates
all equal the normalized gain times the scale. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open Finset
namespace Append
variable {p : Profile} {k : ℕ} {d : ℝ} {G : Frame (p.n+(k+1))} {r : Rule (State p.n)}

lemma mass (h : Matches (p := p) G r d) :
    (∫ w, H G r w ∂G.μ) = d := by
  simpa [action] using h 1 0 (fun _ => 0)

lemma old (h : Matches (p := p) G r d) (i : Fin p.n) :
    (∫ w, H G r w * G.U (Fin.castAdd (k+1) i) w ∂G.μ) = d*p.θ i := by
  have he := h 0 0 (fun j => if i = j then 1 else 0)
  simp only [action,zero_mul,zero_add,ite_mul,one_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte] at he
  exact he

def more (k : ℕ) (b : ℝ) (_ : Fin (k+1)) := scale (k+1)*b

lemma total (k : ℕ) (b : ℝ) : (∑ i, (more k b i)^2)/2 = b^2 := by
  simp only [more,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  linarith only [congrArg (· * b^2) (scale_card k)]

lemma coordinate (hd : 0 < d) (h : Matches (p := p) G r d)
    (i : Fin (p.n+(k+1))) :
    (∫ w, H G r w * G.U i w ∂G.μ) =
      d*Fin.append p.θ (more k (gain G r/d)) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact old h j
  · rw [Fin.append_right]
    change cross G r j = d * (scale (k+1) * (gain G r/d))
    rw [recover_coord]
    field_simp

lemma positive (p : Profile) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ i, 0 ≤ Fin.append p.θ (more k b) i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact p.hθ j
  · rw [Fin.append_right]; exact mul_nonneg (alpha_pos k).le hb

theorem build (hd : 0 < d) (h : Matches (p := p) G r d) (hb : 0 ≤ gain G r/d) :
    Fin.append p.θ (more k (gain G r/d)) ∈ Box.realized (p.n+(k+1)) d := by
  refine ⟨positive p k hb,⟨⟨G,G.moments,H G r,ae_of_all _ (bound G r),
    ⟨finite_H G r,mass h⟩,?_⟩⟩⟩
  intro c v a
  let B := fun (i : Fin (p.n+(k+1))) w => a i * (H G r w * G.U i w)
  have hB (i : Fin (p.n+(k+1))) : Integrable (B i) G.μ := (mul_U G r i).const_mul _
  have hl : Integrable (fun w => c*H G r w + v*(H G r w * G.Z w)) G.μ :=
    ((finite_H G r).const_mul _).add ((mul_Z G r).const_mul _)
  have he (w : G.Ω) : H G r w * G.score c v a w =
      c*H G r w + v*(H G r w * G.Z w) + ∑ i, B i w := by
    rw [Frame.score,mul_add,mul_add,Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only [B,Frame.U]
      ring
  simp_rw [he]
  have hi := integrable_finsetSum Finset.univ (fun i _ => hB i)
  refine ⟨hl.add hi,?_⟩
  rw [integral_add hl hi,integral_add ((finite_H G r).const_mul _)
    ((mul_Z G r).const_mul _),integral_const_mul,integral_const_mul,mass h,orthogonal,
    integral_finsetSum _ (fun i _ => hB i)]
  let y := Fin.append p.θ (more k (gain G r/d))
  have hv (i) : (∫ w, B i w ∂G.μ) = d*(a i * y i) := by
    unfold B y
    rw [integral_const_mul,coordinate hd h]
    ring
  simp_rw [hv]
  rw [← Finset.mul_sum]
  change c*d + v*0 + d*(∑ i, a i * y i) = d*(c + v*0 + ∑ i, a i * y i)
  ring

end Append
end Subthree.Regular
