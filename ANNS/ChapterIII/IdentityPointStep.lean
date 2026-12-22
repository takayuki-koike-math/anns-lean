module

public import ANNS.ChapterIII.IdentityPointComparison

/-! # ANNS III.2.71–72. Extending both forms of the point blow-up stage -/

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

theorem extend_chart [T2Space X] (c : Center A p n)
    (i : A.object ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hp : i.val.base p ∈ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W 1 ∧ Nonempty (Square i c.morphism π) := by
  let := h.hausdorff
  let := h.countable
  let B := h.chart.atlas
  let e : B.object ≅ R := h.chart.identification
  let j := i ≫ e.inv
  have := iso_open e.symm
  have hj : LocallyRingedSpace.IsOpenImmersion j.val := comp_open i e.symm.hom
  obtain ⟨F,hF⟩ := ChartMap.exists_of_open (B := B) j p
  let d := F.pushCenter c
  obtain ⟨D⟩ := F.induced_square c j hF
  have eq : j ≫ e.hom = i := by rw [show j = i ≫ e.inv from rfl,Category.assoc,
    e.inv_hom_id,Category.comp_id]
  have h₀ : Steps e.hom W 0 := .iso (iso_over (example_2_31_i B.manifold)
    (example_2_31_i h) (Components.manifold_reduced B.manifold)
    (Components.manifold_reduced h) e)
  have hx : F.e p ∈ e.hom.val.base ⁻¹' W := by
    rw [mem_preimage,hF,map_comp j e.hom eq]
    exact hp
  refine ⟨_,d.morphism ≫ e.hom,.comp h₀ (Steps.chart d hx),?_⟩
  have k := D.post_iso e
  rwa [eq] at k

theorem extend_point (k : IsComplexManifold T) {x : T.space}
    (hp : k.chart.dimension x = n+1) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hx : i.val.base x ∈ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W 1 ∧
      Nonempty (Square i (blowdown k hp) π) := by
  let := k.hausdorff
  let e := k.chart.identification
  have := iso_open e
  have := comp_open e.hom i
  obtain ⟨G,π,a,⟨D⟩⟩ := extend_chart (origin k hp) (e.hom ≫ i) h (W := W) hx
  exact ⟨G,π,a,Square.pre_iso e i D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
