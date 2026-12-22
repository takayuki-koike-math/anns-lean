module

public import ANNS.ChapterIII.RelativeSupport

/-! # ANNS III.2.71–72. A single point blow-up with the canonical source -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Atlas PointBlowup ComplexTangent
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {A : Atlas X} {B : Atlas Y} {p : X}

open PointChart

theorem Square.change_total (D : Square i ρ π) (e : L ≅ G) :
    Nonempty (Square i ρ (e.hom ≫ π)) := by
  have := iso_open e.symm
  refine ⟨⟨D.lift ≫ e.inv,comp_open D.lift e.symm.hom,?_,?_⟩⟩
  · rw [Category.assoc,e.inv_hom_id_assoc,D.comm]
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      have eq : (D.lift ≫ e.inv) ≫ e.hom ≫ π = ρ ≫ i := by
        rw [Category.assoc,e.inv_hom_id_assoc,D.comm]
      exact ⟨ρ.val.base y,(map_comp _ _ eq y).symm⟩
    · intro hx
      obtain ⟨y,hy⟩ := D.above (x := e.hom.val.base x) hx
      exact ⟨y,(congrArg e.inv.val.base hy).trans
        ((underlyingHomeo e).symm_apply_apply x)⟩

theorem canonical_extension [T2Space X] (c : Center A p n)
    (i : A.object ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Stage π {i.val.base p} ∧
      Nonempty (Square i c.morphism π) := by
  let := h.hausdorff
  let B := h.chart.atlas
  let e : B.object ≅ R := h.chart.identification
  let j := i ≫ e.inv
  have := iso_open e.symm
  have hj : LocallyRingedSpace.IsOpenImmersion j.val := comp_open i e.symm.hom
  obtain ⟨F,hF⟩ := ChartMap.exists_of_open (B := B) j p
  let d := F.pushCenter c
  obtain ⟨D⟩ := F.induced_square c j hF
  have eq : j ≫ e.hom = i := by
    rw [show j = i ≫ e.inv from rfl,Category.assoc,e.inv_hom_id,Category.comp_id]
  have ht : h.chart.dimension (F.e p) = n + 1 := d.dimension
  obtain ⟨u,hu⟩ := PointBlowup.independent h ht d
  have hx : F.e p = i.val.base p := hF p
  have ha : Stage (blowdown h ht) {i.val.base p} := by
    rw [← hx]
    exact .point h ht
  refine ⟨_,blowdown h ht,ha,?_⟩
  have he := D.post_iso e
  rw [eq] at he
  obtain ⟨E⟩ := he
  rw [← hu]
  exact E.change_total u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
