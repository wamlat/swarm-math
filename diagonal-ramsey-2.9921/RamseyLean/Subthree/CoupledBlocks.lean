import Subthree.FrameBlocks
import Subthree.SelectorRule

/-! Replace the linear variable by a function of the new block
without changing the law seen by the selector. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset _root_.Subthree.Regular.Frame GammaLaw Coupling

namespace Append

abbrev State (n : ℕ) := (Fin n → ℝ) × ℝ
abbrev Block (n k : ℕ) := (Fin n → ℝ) × (Fin (k+1) → ℝ)

variable {n k : ℕ}

def radius (y : Fin (k+1) → ℝ) := (∑ i, (y i)^2)/2

lemma radius_meas : Measurable (radius (k := k)) := by unfold radius; fun_prop

theorem radius_dist (k : ℕ) :
    (stdLaw (Fin (k+1))).map radius = gammaMeasure (shape k) 1 := by
  let H := standardFrame (k+1)
  have h := H.radius_law Finset.univ (by simp)
  rw [← H.vector_law,Measure.map_map radius_meas H.vector_measurable]
  simpa only [card_univ,Fintype.card_fin] using! h

def join (w : Block n k) : State n := (w.1,toNormal (shape k) (radius w.2))

lemma join_meas : Measurable (join (n := n) (k := k)) :=
  measurable_fst.prodMk ((to_measurable (positive k)).comp (radius_meas.comp measurable_snd))

lemma join_dist (n k : ℕ) :
    ((stdLaw (Fin n)).prod (stdLaw (Fin (k+1)))).map join =
    (stdLaw (Fin n)).prod (gaussianReal 0 1) := by
  have h := (to_measurable (positive k)).comp (radius_meas (k := k))
  change Measure.map (Prod.map id (toNormal (shape k) ∘ radius)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id h,Measure.map_id,
    ← Measure.map_map (to_measurable (positive k)) radius_meas,radius_dist,backward (positive k)]

def rotate (e : Equiv.Perm (Fin (k+1))) (w : Block n k) : Block n k :=
  (w.1,w.2 ∘ e)

lemma rotate_meas (e : Equiv.Perm (Fin (k+1))) :
    Measurable (rotate (n := n) e) := by
  exact measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (e i)).comp measurable_snd)

lemma rotate_dist (n : ℕ) (e : Equiv.Perm (Fin (k+1))) :
    ((stdLaw (Fin n)).prod (stdLaw (Fin (k+1)))).map (rotate e) =
    (stdLaw (Fin n)).prod (stdLaw (Fin (k+1))) := by
  let H := standardFrame (k+1)
  have h : Measurable (fun y : Fin (k+1) → ℝ => y ∘ e) :=
    Measurable.of_eval (fun i => measurable_pi_apply (e i))
  change Measure.map (Prod.map id (fun y => y ∘ e)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id h,Measure.map_id]
  congr 1
  rw [← H.vector_law,Measure.map_map h H.vector_measurable,H.vector_law]
  exact H.block_law e.injective

lemma invariant (e : Equiv.Perm (Fin (k+1))) (w : Block n k) :
    join (rotate e w) = join w := by
  simp only [join,rotate,radius,Function.comp_apply,Equiv.sum_comp e (fun i => w.2 i ^ 2)]

variable (G : Frame (n+(k+1)))

def parts (w : G.Ω) : Block n k :=
  (G.block (Fin.castAdd (k+1)) w,G.block (Fin.natAdd n) w)

lemma parts_meas : Measurable (parts G) :=
  (G.block_measurable _).prodMk (G.block_measurable _)

lemma parts_dist : G.μ.map (parts G) = (stdLaw (Fin n)).prod (stdLaw (Fin (k+1))) :=
  G.blocks

def sample (w : G.Ω) : State n := join (parts G w)
def rad (w : G.Ω) := radius (parts G w).2

lemma sample_meas : Measurable (sample G) := join_meas.comp (parts_meas G)
lemma rad_meas : Measurable (rad G) := radius_meas.comp (parts_meas G).snd

theorem sample_law : G.μ.map (sample G) = (stdLaw (Fin n)).prod (gaussianReal 0 1) := by
  rw [show sample G = join ∘ parts G from rfl,← Measure.map_map join_meas (parts_meas G),
    parts_dist,join_dist]

theorem rad_law : G.μ.map (rad G) = gammaMeasure (shape k) 1 := by
  rw [show rad G = radius ∘ G.block (Fin.natAdd n) from rfl,
    ← Measure.map_map radius_meas (G.block_measurable _),
    G.block_law (Fin.natAdd_injective _ _),radius_dist]

end Append
end Subthree.Regular
