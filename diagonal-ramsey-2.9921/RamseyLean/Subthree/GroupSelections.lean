import Subthree.GroupPickBounds

/-! Projecting the stage selections to the original graph preserves their number on each successful stage. -/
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
variable {B : Fin d → ∀ i, L i → Finset (L i) → Prop}

def localSelections (R S : Lists W L n) (B : Fin d → ∀ i, L i → Finset (L i) → Prop) (i : ℕ)
    (w : Loeb.Pair W i) : ℝ :=
  (picks (R.distinctGroups S i) (fun j => R.localSet S (B j) i w)).card

def stageSelections (R S : Lists W L n) (r : ℕ) (B : Fin d → ∀ i, L i → Finset (L i) → Prop) :=
  paired ((R.leftStage S r).classWords (R.rightStage S r)
    (fun i => pullPairs (Patterns r) (R.distinctGroups S i)) (fun j => R.stageClass S r (B j)))

lemma stage_picks (hu : R.Binary) (hv : S.Binary) (r : ℕ)
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    R.stageSelections S r B i w =
      ((picks (pullPairs (Patterns r) (R.distinctGroups S i))
        (fun j => R.stageSet S r (B j) i w)).card:ℝ) :=
  Bits.pick_count (u := (R.leftStage S r).f i) (v := (R.rightStage S r).f i)
    (hu.stage _ _ _ i) (hv.stage _ _ _ i) _ (fun j => R.stageClass S r (B j) i) w

lemma picks_exact (hu : R.Binary) (hv : S.Binary) (hr : pairLevel (n i) ≤ Labels.radius r)
    (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) :
    R.stageSelections S r B i w = R.localSelections S B i w := by
  rw [stage_picks hu hv,localSelections]
  exact congrArg Nat.cast (picks_project _ _ _ (R.labelAt S r i w)
    (fun j => exact_member hu hr he (P := B j)))

end Subthree.Frob.Lists
