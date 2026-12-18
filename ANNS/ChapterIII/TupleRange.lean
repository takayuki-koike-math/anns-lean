module

public import ANNS.ChapterIII.ModelMap
public import ANNS.ChapterIII.LocalSectionPull

/-! # ANNS III.2.34. Shrinking a tuple into the given target while retaining all its sections -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

variable (a : Fin m → Sections R.space U) {V : Opens R.space}

def onWindow (j : V ≤ U) (k : Fin m) : Sections (R.restrict V).space ⊤ :=
  ClosedChart.pull (LocRingSpC.inclusion R V) (U := U) (fun x ↦ j x.property) (a k)

theorem tuple_value (j : V ≤ U) (x : V) (k : Fin m) :
    tuple (onWindow a j) x k = R.value (U := U) ⟨x.val,j x.property⟩ (a k) := by
  refine (congrArg ((R.restrict V).germValue x)
    (ClosedChart.germ_pull (LocRingSpC.inclusion R V) (U := U) (fun y ↦ j y.property)
      (a k) x)).trans ?_
  refine (congrArg ((R.restrict V).germValue x)
    (PresheafedSpace.stalkMap_germ_apply (LocRingSpC.inclusion R V).val.toHom U x
      (j x.property) (a k))).trans ?_
  exact LocRingSpC.remark_3_95 (LocRingSpC.inclusion R V) (V := U) ⟨x,j x.property⟩ (a k)

theorem shrink (h : Modeled R) (x : U)
    (hx : (fun k ↦ R.value (U := U) x (a k)) ∈ Δ) :
    ∃ (V : Opens R.space) (j : V ≤ U), x.val ∈ V ∧ ∀ y, tuple (onWindow a j) y ∈ Δ := by
  let f : U → H m := tuple (onWindow a le_rfl)
  have hf : Continuous f := tuple_continuous (h.restrict U) _
  have e : f x = fun k ↦ R.value (U := U) x (a k) := funext (tuple_value a le_rfl x)
  have hx' : f x ∈ Δ := e.symm ▸ hx
  let V : Opens R.space := ⟨Subtype.val '' (f ⁻¹' Δ),
    U.isOpen.isOpenMap_subtypeVal _ (Δ.isOpen.preimage hf)⟩
  have j : V ≤ U := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  refine ⟨V,j,⟨x,hx',rfl⟩,?_⟩
  rintro ⟨_,y,hy,rfl⟩
  have eq : tuple (onWindow a j) ⟨y.val,⟨y,hy,rfl⟩⟩ = f y := funext fun k ↦
    (tuple_value a j _ k).trans (tuple_value a le_rfl y k).symm
  exact eq.symm ▸ (show f y ∈ Δ from hy)

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
