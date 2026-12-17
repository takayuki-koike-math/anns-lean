module

public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.2. Holomorphic maps versus locally ringed morphisms for the given sheaves -/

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
    {n m : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace Modeled

variable (h : Modeled R) (hS : Modeled S)

/-- The definition uses only charts at the two points. Arbitrary compatible choices give
the same maps, as stated by 'any_coordinates'. -/
def Hol (F : R.space → S.space) := h.atlas.Regular hS.atlas F

theorem any_coordinates {F : R.space → S.space} :
    Hol h hS F ↔ Continuous F ∧
    ∀ (x : R.space) (a : Patch R x) (b : Patch S (F x)),
      AnalyticAt ℂ (Chart.coord a.toChart b.toChart F) (a.toChart.e x) := by
  refine ⟨fun hf ↦ ⟨Regular.continuous hf,fun z a b ↦ ?_⟩,?_⟩
  · exact ((coordinates (induced_admits h.patches a) (induced_admits hS.patches b)
      a.center_mem b.center_mem).mp (hf z)).2
  · exact fun ⟨hc,ht⟩ z ↦ ⟨hc.continuousAt,ht z (h.patches z) (hS.patches _)⟩

def identification : h.atlas.object ≅ R := Reconstruction.iso h.patches

def mapEquiv : {F : R.space → S.space // Hol h hS F} ≃ (R ⟶ S) :=
  (maps h.atlas hS.atlas).trans (Iso.homCongr h.identification hS.identification)

theorem mapEquiv_base (f : {F : R.space → S.space // Hol h hS F}) (z : R.space) :
    (mapEquiv h hS f).val.base z = f.val z := rfl

theorem mapEquiv_symm (f : R ⟶ S) (z : R.space) :
    ((mapEquiv h hS).symm f).val z = f.val.base z := rfl

theorem hol_base (f : R ⟶ S) : Hol h hS f.val.base :=
  ((mapEquiv h hS).symm f).property

include h hS in
theorem ext {f g : R ⟶ S} (he : ∀ z : R.space, f.val.base z = g.val.base z) : f = g :=
  (mapEquiv h hS).symm.injective (Subtype.ext (funext he))

theorem unique_map {F : R.space → S.space} (hf : Hol h hS F) :
    ∃! f : R ⟶ S, ∀ z, f.val.base z = F z :=
  ⟨mapEquiv h hS ⟨F,hf⟩,fun _ ↦ rfl,fun _ he ↦ ext h hS he⟩

def isoEquiv : h.atlas.Biholo hS.atlas ≃ (R ≅ S) :=
  (Biholo.isoEquiv h.atlas hS.atlas).trans (Iso.isoCongr h.identification hS.identification)

theorem dim_iso (e : R ≅ S) (z : R.space) : h.dimension z = hS.dimension (e.hom.val.base z) :=
  ((isoEquiv h hS).symm e).dim_eq z

end Modeled

end ANNS.ChapterIII.ComplexGeometry
