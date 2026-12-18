module

public import ANNS.ChapterIII.SpaceBundleIso

/-! # ANNS III.2.58. Actual fibre coordinates, continuous chart lifts and the inverse change formula -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Object
variable {P Q : Object X r} {ι : Type}

variable (P : Object X r)

def frame (i : P.A.I) (x : X.space) (hi : x ∈ P.A.U i) : P.V x ≃ₗ[ℂ] H r := by
  letI := P.linear i
  exact (P.charts.trivialization i).linearEquivAt ℂ x ((P.mem i).mpr hi)

theorem frame_apply (i : P.A.I) (x : X.space) (hi : x ∈ P.A.U i) (v : P.V x) :
    P.frame i x hi v = (P.charts.trivialization i ⟨x,v⟩).2 := rfl

theorem frame_symm (i : P.A.I) (x : X.space) (hi : x ∈ P.A.U i) (v : H r) :
    TotalSpace.mk' (H r) x ((P.frame i x hi).symm v) =
      P.charts.chartLift i (⟨x,(P.mem i).mpr hi⟩,v) :=
  (P.charts.trivialization i).mk_symm ((P.mem i).mpr hi) v

theorem transition (i j : P.A.I) (x : X.space)
    (hi : x ∈ P.A.U i) (hj : x ∈ P.A.U j) (v : H r) :
    P.frame i x hi ((P.frame j x hj).symm v) = realize X (P.A.matrix i j) x • v := by
  rw [P.frame_apply,← P.change _ _ _ hi hj]
  have e := P.charts.transition_formula i j x ((P.mem i).mpr hi) ((P.mem j).mpr hj) v
  exact (congrArg (fun z ↦ (P.charts.trivialization i z).2) (P.frame_symm j x hj v)).trans
    (congrArg Prod.snd e)

theorem frame_change (i j : P.A.I) (x : X.space)
    (hi : x ∈ P.A.U i) (hj : x ∈ P.A.U j) (v : P.V x) :
    P.frame i x hi v = realize X (P.A.matrix i j) x • P.frame j x hj v := by
  rw [← P.transition i j x hi hj, LinearEquiv.symm_apply_apply]

theorem fibreRank (x : X.space) : Module.finrank ℂ (P.V x) = r := by
  obtain ⟨i,hi⟩ := P.charts.cover x
  exact (P.frame i x ((P.mem i).mp hi)).finrank_eq.trans (Module.finrank_fin_fun ℂ)

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
