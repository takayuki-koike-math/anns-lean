module

public import ANNS.ChapterIII.BundleValueOperations
public import ANNS.ChapterIII.SpaceBundleClasses

/-! # ANNS III.2.58. Holomorphic coefficient sections are continuous in the total space -/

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

theorem continuous (h : IsComplexSpace X) {s : ∀ x : D, P.V x.val} (hs : P.Holomorphic D s) :
    Continuous (fun x : D ↦ TotalSpace.mk' (H r) x.val (s x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := P.charts.cover x.val
  obtain ⟨v,hv⟩ := hs i
  let Z : Set D := Subtype.val ⁻¹' (P.charts.trivialization i).baseSet
  have hz : IsOpen Z :=
    (P.charts.trivialization i).open_baseSet.preimage continuous_subtypeVal
  suffices ContinuousOn (fun x : D ↦ TotalSpace.mk' (H r) x.val (s x)) Z from
    this.continuousAt (hz.mem_nhds (show x ∈ Z from hi))
  rw [continuousOn_iff_continuous_domRestrict]
  let t : Z → ↥(D ⊓ P.A.U i) := fun y ↦ ⟨y.val.val,y.val.property,(P.mem i).mp y.property⟩
  let b : Z → (P.charts.trivialization i).baseSet := fun y ↦ ⟨y.val.val,y.property⟩
  have ht : Continuous t :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hb : Continuous b :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hc : Continuous (fun y : Z ↦ vector X (t y) v) :=
    continuous_pi fun j ↦ (ReducedFunctions.continuous_value h (v j)).comp ht
  refine ((P.charts.continuous_chartLift i).comp (hb.prodMk hc)).congr ?_
  intro y
  refine (P.frame_symm i y.val.val ((P.mem i).mp y.property) (vector X (t y) v)).symm.trans ?_
  rw [← hv]
  exact congrArg (TotalSpace.mk' (H r) y.val.val)
    ((P.frame i y.val.val ((P.mem i).mp y.property)).symm_apply_apply (s y.val))

theorem continuous_values (h : IsComplexSpace X) (hr : Reduced X)
    (s : sec P.sections D) :
    Continuous (fun x : D ↦ TotalSpace.mk' (H r) x.val ((P.values h hr D s).val x)) :=
  P.continuous h (P.values h hr D s).property

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
