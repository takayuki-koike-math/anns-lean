module

public import ANNSUedaBridge.CompactHolomorphic
public import ANNS.ChapterIII.BumpFrechet

/-! # ANNS IV.2.27. The compact-open Fréchet spaces on a countable surface atlas. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open ANNS.ChapterIII Oka.AnalyticSheaf
open scoped Manifold ContDiff Classical
namespace Functions
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] {U V : Opens X}
variable {x p : X}

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

def space (U : Opens X) : Submodule ℂ C(U,ℂ) where
  carrier := {f | ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (lift f) U}
  zero_mem' := (coordinate_test _).mpr fun p => (Holomorphic.compactAlgebra (region U p)).zero_mem
  add_mem' {f g} hf hg := (coordinate_test _).mpr fun p =>
    (Holomorphic.compactAlgebra (region U p)).add_mem ((coordinate_test f).mp hf p)
      ((coordinate_test g).mp hg p)
  smul_mem' z f hf := (coordinate_test _).mpr fun p =>
    (Holomorphic.compactAlgebra (region U p)).toSubmodule.smul_mem z ((coordinate_test f).mp hf p)

def ofFunction (U : Opens X) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f U) : space U := by
  let g : C(U,ℂ) := ⟨fun x => f x.val, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  exact ⟨g,hf.congr (fun _ h => lift_val g h)⟩

def ev (x : X) (h : x ∈ U) : space U →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ (⟨x,h⟩ : U)).comp (space U).subtypeL

theorem value (a : space U) (hx : x ∈ U) : lift a.val x = ev x hx a :=
  lift_val a.val hx

theorem regular (a : space U) : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (lift a.val) U :=
  a.property

scoped instance group (U : Opens X) : IsUniformAddGroup (space U) := by
  let _ := Bumping.Runge.uniform_function ↥U
  exact (space U).toAddSubgroup.isUniformAddGroup

scoped instance complete (U : Opens X) [T2Space X] : CompleteSpace (space U) := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  let _ := U.isOpen.locallyCompactSpace
  exact (closed U).completeSpace_coe

scoped instance countable (U : Opens X) [T2Space X] [SecondCountableTopology U] :
    FirstCountableTopology (space U) := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  let _ := U.isOpen.locallyCompactSpace
  exact IsInducing.firstCountableTopology (f := (space U).subtype) .subtypeVal

scoped instance convex (U : Opens X) : LocallyConvexSpace ℝ (space U) :=
  inferInstanceAs (LocallyConvexSpace ℝ ((space U).restrictScalars ℝ))

end Functions

end
end ANNS.ChapterIV.JetTopology
