module

public import ANNS.ChapterII.FreeGermsFinite

/-! # ANNS II.3.103, Stacks 01C6. A spanning family remains a spanning family after arbitrary scalar extension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


open PullbackStalk
open scoped TensorProduct
variable (v : I → sec M U) (h : Generates v)

theorem span_map {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (a : I → A) (b : I → B)
    (l : A →ₗ[R] B) (hl : Function.Surjective l)
    (e : ∀ i, l (a i) = b i) (ha : Submodule.span R (Set.range a) = ⊤) :
    Submodule.span R (Set.range b) = ⊤ := by
  have hb : b = l ∘ a := funext fun i ↦ (e i).symm
  rw [hb,Set.range_comp,← Submodule.map_span,ha,Submodule.map_top,LinearMap.range_eq_top]
  exact hl

include h in
theorem generates_pull {Y : RingedSpace.{u}} (f : Y ⟶ X) :
    Generates (fun i ↦ pullSection f M U (v i)) := by
  intro y hy
  let := algebra f y
  let z := atBase f y
  let a : I → stalk M z := fun i ↦ germ M (show z ∈ U from hy) (v i)
  apply span_map (fun i ↦ (1 : Y.presheaf.stalk y) ⊗ₜ[X.presheaf.stalk z] a i) _
    (linearEquiv f y M).toLinearMap (linearEquiv f y M).surjective
  · exact fun i ↦ one_germ f y M (show z ∈ U from hy) (v i)
  · have ha : Submodule.span (X.presheaf.stalk z) (Set.range a) = ⊤ := h z hy
    have hb := congrArg (Submodule.baseChange (Y.presheaf.stalk y)) ha
    rw [Submodule.baseChange_top,Submodule.baseChange_span,← Set.range_comp] at hb
    exact hb

theorem pull_finiteType {Y : RingedSpace.{u}} (f : Y ⟶ X) (hm : M.IsFiniteType) :
    ((inverse f).obj M).IsFiniteType := by
  apply finiteType_iff.mpr
  intro y
  obtain ⟨D,hd,I,hI,v,hv⟩ := finiteType_iff.mp hm (atBase f y)
  exact ⟨preimage f D,hd,I,hI,_,generates_pull v hv f⟩

end ANNS.ChapterII.Ringed.FreeGerms.Family
