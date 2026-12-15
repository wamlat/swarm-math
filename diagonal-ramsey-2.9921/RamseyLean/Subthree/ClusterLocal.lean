import Subthree.ClusterChoice

/-! Any predicate of a position and its matched neighbours can be encoded by a fixed label class at each stage. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}

def stageClass (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop) (i : ℕ) :
    Set (L i × Patterns r) :=
  {t | P i t.1 (readGroup (R.larger S i) r t.1 t.2)}

def stageSet (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop)
    (i : ℕ) (w : Loeb.Pair W i) :=
  withinClass ((R.leftStage S r).f i) ((R.rightStage S r).f i) (R.stageClass S r P i) w

omit [∀ i, DecidableEq (L i)] in
def component (R S : Lists W L n) (i : ℕ) (w : Loeb.Pair W i) (l : L i) :=
  (R.found S i w).filter (link (R.larger S i) (pairLevel (n i)) l)

def localSet (R S : Lists W L n) (P : ∀ i, L i → Finset (L i) → Prop) (i : ℕ)
    (w : Loeb.Pair W i) :=
  (R.found S i w).filter fun l => P i l (R.component S i w l)

def labelAt (R S : Lists W L n) (r i : ℕ) (w : Loeb.Pair W i) (l : L i) :=
  record (R.larger S i) r (R.f i) (S.f i) w l

lemma stage_member (R S : Lists W L n) (t : L i × Patterns r) :
    t ∈ R.stageSet S r P i w ↔ t.1 ∈ R.found S i w ∧ t.2 = R.labelAt S r i w t.1 ∧
      P i t.1 (readGroup (R.larger S i) r t.1 t.2) := by
  rw [stageSet,withinClass,mem_filter,← and_assoc]
  exact and_congr_left' (stage_matches R S r i w t)

end Subthree.Frob.Lists
