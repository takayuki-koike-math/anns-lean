module

public import ANNS.ChapterIII.WindowRelations
public import ANNS.ChapterIII.DomainComparison
public import ANNS.ChapterIII.ManifoldDimension
public import ANNS.ChapterII.RingedAdjunction

/-! # ANNS III.2.5. Oka I on the actual structure sheaf, with no purity restriction -/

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

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

open Coherence LocallyRingedSpace.IsOpenImmersion

/-- The very same sheaf of rings used for modules in II.3.99. -/
abbrev structureSheaf (R : LocRingSpC) : RingSheaf R.space := Modules.ring R.space.toRingedSpace

def extendEquiv (f : R ⟶ S) [LocallyRingedSpace.IsOpenImmersion f.val] (W : Opens R.space) :
    Coeff (structureSheaf R) W ≃+* Coeff (structureSheaf S) (imageOpen f W) :=
  RingEquiv.ofBijective (extend f W) ((ConcreteCategory.isIso_iff_bijective
    (invApp f.val W)).mp inferInstance)

def Patch.window (P : Patch R x) :
    Window.Sections P.i.val.base P.immersion.base_open (structureSheaf R) (holomorphicSheaf P.V) where
  push W := (domainSections P.V W).trans (extendEquiv P.i W)
  natural {T V} j s := by
    exact ConcreteCategory.congr_hom (inv_naturality P.i.val (homOfLE j).op)
      (domainSections P.V V s)

theorem Modeled.coherent (h : Modeled R) : CoherentRing (structureSheaf R) := by
  apply Window.coherent_of_cover
  intro p
  let P := h.patches p
  exact ⟨P.V,inferInstance,holomorphicSheaf P.V,P.i.val.base,P.immersion.base_open,
    ⟨P.center,P.atCenter⟩,⟨P.window⟩,theorem_1_41 P.dim P.V⟩

theorem corollary_2_5_coherent (h : IsComplexManifold R) : CoherentRing (structureSheaf R) :=
  h.chart.coherent

theorem Atlas.coherent (A : Atlas X) : CoherentRing A.scalarSheaf :=
  A.modeled.coherent

end ANNS.ChapterIII.ComplexGeometry
