module

public import Oka.AnalyticSpaceEquationsChart

/-! Local presentation of every bundled analytic space as a zero space, with the full ideal and all nilpotents retained. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]

theorem equation_chart_embedded (h : Embeddable X) (x : X) : EquationChart X x := by
  obtain ⟨I,t,V,j,k⟩ := h
  let e := k.iso
  have u := (equation_chart_closed k.defining (e.hom.base x)).map
    (OpenImmersion.of_iso e.symm)
  have l : e.inv.base (e.hom.base x) = x := base_apply e.hom_inv_id x
  exact l ▸ u

theorem equation_chart (x : X) : EquationChart X x := by
  obtain ⟨U,h,k⟩ := locally_embeddable x
  exact (equation_chart_embedded k (⟨x,h⟩ : U)).map (OpenPart.immersion U)

theorem equation_chart_in (x : X) (U : Opens X) (h : x ∈ U) :
    ∃ (I : Type) (_ : Fintype I) (V : Opens (space I))
      (J : Type) (_ : Fintype J) (v : J → Coeff (OpenPart.space V).R ⊤)
      (i : (zeroIdeal v).space ⟶ X), OpenImmersion i ∧ x ∈ Set.range i.base ∧
        Set.range i.base ⊆ U := by
  obtain ⟨I,t,V,J,r,v,j,k,z,e⟩ := equation_chart (X := OpenPart.space U) (⟨x,h⟩ : U)
  refine ⟨I,t,V,J,r,v,j ≫ OpenPart.inclusion U,(OpenPart.immersion U).comp k,
    ⟨z,congrArg Subtype.val e⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (j.base p).property
end Oka.Grauert.AnalyticSpace.Coordinates
