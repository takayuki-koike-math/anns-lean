module

public import ANNS.ChapterIII.ReductionMap
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # ANNS III.2.38. The reduction endofunctor of complex spaces and its effect on analytic subsets -/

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

open LocalCoordinates

namespace Reduction

open DefiningIdeal

def onSpaces : CpxSp ⥤ CpxSp where
  obj X := CpxSp.ofSpace (object X.obj) (complex X.property)
  map f := complexSpaces.homMk (map f.hom)
  map_id X := CpxSp.inclusion.map_injective (functor.map_id X.obj)
  map_comp f g := CpxSp.inclusion.map_injective (functor.map_comp f.hom g.hom)

def canonicalMap : onSpaces ⟶ 𝟭 CpxSp where
  app X := complexSpaces.homMk (inclusion X.obj)
  naturality _ _ f := CpxSp.inclusion.map_injective (map_comp f.hom)

def fixedSpace (X : CpxSp) (h : Reduced X.obj) : onSpaces.obj X ≅ X :=
  complexSpaces.isoMk (fixed h)

def twice (X : CpxSp) : onSpaces.obj (onSpaces.obj X) ≅ onSpaces.obj X :=
  fixedSpace (onSpaces.obj X) (reduced X.obj)

theorem analytic_image (h : IsComplexSpace R) {B : Set (object R).space}
    (hB : AnalyticSubset (object R) B) : AnalyticSubset R (topology R '' B) :=
  IdealComparison.image_analytic (nil R) B (nil_coherent h).1 hB

theorem analytic_iff (h : IsComplexSpace R) :
    AnalyticSubset (object R) (topology R ⁻¹' A) ↔ AnalyticSubset R A := by
  constructor
  · intro ha
    have he := analytic_image h ha
    rwa [Set.image_preimage_eq _ (topology R).surjective] at he
  exact fun ha ↦ analytic_preimage ha (inclusion R)

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
