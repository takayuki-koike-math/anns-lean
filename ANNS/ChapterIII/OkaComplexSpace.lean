module

public import ANNS.ChapterIII.OkaCoordinates
public import ANNS.ChapterIII.OkaClosedIdeal
public import ANNS.ChapterIII.QuotientPatch
public import ANNS.ChapterIII.ManifoldQuotients

/-! # Analytic spaces satisfy the ANNS local coherent quotient condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

open LocRingSpC

theorem quotient_at {R T : LocRingSpC} (h : IsComplexSpace T)
    (U : Opens R.space) (e : R.restrict U ≅ T) {x : R.space} (hx : x ∈ U) :
    QuotientModeledAt R x := by
  let z : (R.restrict U).space := (⟨x,hx⟩ : U)
  let P := h.patch (e.hom.val.base z)
  let i := P.i ≫ e.inv ≫ inclusion R U
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := by
    change LocallyRingedSpace.IsOpenImmersion
      (P.i.val ≫ (LocRingSpC.forget.mapIso e).inv ≫ R.space.ofRestrict U.isOpenEmbedding)
    infer_instance
  let W : Opens R.space := ⟨Set.range i.val.base,hi.base_open.isOpen_range⟩
  have k : x ∈ W := by
    refine ⟨P.center,?_⟩
    change (inclusion R U).val.base (e.inv.val.base (P.i.val.base P.center)) = x
    rw [P.atCenter]
    exact congrArg (fun g : R.restrict U ⟶ R.restrict U ↦
      (inclusion R U).val.base (g.val.base z)) e.hom_inv_id
  have : LocallyRingedSpace.IsOpenImmersion (inclusion R W).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  refine ⟨W,k,P.dim,P.domain,P.ideal,P.coherent,⟨sameRange (inclusion R W) i ?_⟩⟩
  exact Subtype.range_val

/-- Use the Oka coordinate immersion and its coherent direct image ideal,
retaining the scheme structure of each chart. -/
theorem complex (X : AnalyticSpace) : IsComplexSpace (object X) := by
  refine ⟨X.hausdorff,X.countable,?_⟩
  intro x
  obtain ⟨U,hx,I,_,V,j,k⟩ := Coordinates.locally_embeddable (X := X) x
  have t := (definingIdeal j).isComplexSpace (coordinates_open V) (coherent_ideal j k.proper).1
  exact quotient_at (R := object X) t U (closedIso j k) hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

