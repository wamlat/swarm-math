import Subthree.RunLossLocal

/-! Resolve a pairing into one linear form per position of the first row. Transposition exchanges the roles of the two rows. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

def rowForm (μ : Weights W) (v : W → I → ℝ) (K : I → W → W → ℝ) (i : W) (l : I) :=
  μ.mean (fun j => v j l * K l i j)

lemma hits_rows (μ : Weights W) (u v : W → I → ℝ) (K : I → W → W → ℝ) :
    onHits μ u v K = μ.mean (fun i => ∑ l, u i l * rowForm μ v K i l) := by
  rw [onHits,Wick.squared_mean μ (fun i j => ∑ l, u i l * v j l * K l i j),Weights.avg_rows]
  simp only [mul_assoc,mean_fin,Weights.mean_scale,rowForm]

lemma hits_flip (μ : Weights W) (u v : W → I → ℝ) (K : I → W → W → ℝ) :
    onHits μ u v K = onHits μ v u (fun l i j => K l j i) := by
  rw [onHits,onHits,Wick.squared_mean μ (fun i j => ∑ l, u i l * v j l * K l i j),
    Wick.squared_mean μ (fun i j => ∑ l, v i l * u j l * K l j i),Weights.avg_rows,Weights.avg_rows,
    Weights.mean_comm]
  simp only [mul_comm (u _ _) (v _ _)]

end Subthree.Labels
