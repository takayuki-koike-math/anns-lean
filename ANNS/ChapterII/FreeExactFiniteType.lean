module

public import ANNS.ChapterII.FreeExactLifts

/-! # ANNS II.3.103, II.3.108. Pass finite type to quotients, extensions and arbitrary cokernels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}

theorem generates_quotient (g : M ⟶ N) [Epi g] {v : I → sec M U} (hv : Generates v) :
    Generates (fun i ↦ g.val.app (op U) (v i)) := by
  intro y hy
  exact span_map (fun i ↦ germ M hy (v i)) _ (pointMap y g)
    ((TensorStalk.epi_iff g).mp inferInstance y) (fun i ↦ pointMap_germ g hy (v i)) (hv y hy)

theorem quotient (g : M ⟶ N) [Epi g] (h : M.IsFiniteType) : N.IsFiniteType := by
  apply finiteType_iff.mpr
  intro y
  obtain ⟨D,hd,I,hI,v,hv⟩ := finiteType_iff.mp h y
  exact ⟨D,hd,I,hI,_,generates_quotient g hv⟩

theorem cokernel (g : M ⟶ N) (h : N.IsFiniteType) : (Limits.cokernel g).IsFiniteType :=
  quotient (Limits.cokernel.π g) h

theorem extension (h : C.Exact) [Epi C.g] (h₁ : C.X₁.IsFiniteType) (h₃ : C.X₃.IsFiniteType) :
    C.X₂.IsFiniteType := by
  apply finiteType_iff.mpr
  intro y
  obtain ⟨U,hu,I,hI,v,hv⟩ := finiteType_iff.mp h₁ y
  obtain ⟨V,hv',K,hK,w,hw⟩ := finiteType_iff.mp h₃ y
  obtain ⟨D,k,b,hd,hb⟩ := InternalHom.finite_lift C.g w y hv'
  exact ⟨U ⊓ D,⟨hu,hd⟩,I ⊕ K,inferInstance,_,generates v w k b hb h hv hw⟩

theorem finiteType_iff (h : C.ShortExact) (h₁ : C.X₁.IsFiniteType) :
    C.X₂.IsFiniteType ↔ C.X₃.IsFiniteType := by
  have := h.epi_g
  exact ⟨quotient C.g,extension h.exact h₁⟩

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
