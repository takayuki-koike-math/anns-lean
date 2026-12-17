module

public import ANNS.ChapterIII.AnnularCover
public import ANNS.ChapterIII.AffineCoordinates

/-! # ANNS III.2.25. Parametrization of the double overlap by the exact annulus -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace Annuli

open AnnularExponential

theorem annulus_small (i : Fin 2) (z : AnnularExponential.domain) :
    annulusMap z ∈ small i := by
  fin_cases i
  · exact (outside (show (1:Fin 2) ≠ 0 by decide) _).mpr z.property.1
  · exact (inside _).mpr z.property.2

abbrev overlap : Opens (Space 1) := small 1 ⊓ small 0

theorem overlap_radial {x : Space 1} (hx : x ∈ overlap) :
    coord 1 x ∈ AnnularExponential.domain := by
  refine ⟨(outside (show (1:Fin 2) ≠ 0 by decide) _).mp ?_,hx.1.2⟩
  rw [affine_coord (i := 1) (x := x) hx.1.1]
  exact hx.2

def annulusHomeo : AnnularExponential.domain ≃ₜ overlap where
  toFun z := ⟨annulusMap z,annulus_small 1 z,annulus_small 0 z⟩
  invFun x := ⟨coord 1 x.val,overlap_radial x.property⟩
  left_inv z := Subtype.ext (annulusMap_z z)
  right_inv x := Subtype.ext (affine_coord (i := 1) x.property.1.1)
  continuous_toFun := annulusMap_cont.subtype_mk _
  continuous_invFun :=
    ((coord_cont 1).comp_continuous continuous_subtypeVal (fun x ↦ x.property.1.1)).subtype_mk _

def onOverlap {E : Type} [TopologicalSpace E] [One E] (f : C(AnnularExponential.domain,E))
    (x : Space 1) : E := if hx : x ∈ overlap then f (annulusHomeo.symm ⟨x,hx⟩) else 1

theorem onOverlap_eq {E : Type} [TopologicalSpace E] [One E] (f : C(AnnularExponential.domain,E))
    (z : AnnularExponential.domain) : onOverlap f (annulusMap z) = f z := by
  rw [onOverlap,dite_eq_left (show annulusMap z ∈ overlap from ⟨annulus_small 1 z,annulus_small 0 z⟩)]
  exact congrArg f (annulusHomeo.symm_apply_apply z)

theorem onOverlap_cont {E : Type} [TopologicalSpace E] [One E] (f : C(AnnularExponential.domain,E)) :
    ContinuousOn (onOverlap f) overlap := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (f.continuous.comp annulusHomeo.symm.continuous).congr ?_
  intro x
  change f (annulusHomeo.symm x) = onOverlap f x.val
  rw [onOverlap,dite_eq_left x.property]

end Annuli

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
