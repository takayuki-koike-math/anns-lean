module

public import Oka.SteinFactorCharts

/-! The coordinate axiom produces actual local presentations in finite-dimensional vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


open Stein.Open

theorem embedding {s : I → A.Global} (h : A.Coordinates s U) :
    Topology.IsEmbedding (fun x : U => A.tuple s x.val) := by
  let F := fun x : U => A.tuple s x.val
  have hc : Continuous F := (A.tuple_cont s).comp continuous_subtypeVal
  refine ⟨⟨TopologicalSpace.ext_nhds fun x => ?_⟩,fun x y e =>
    Subtype.ext (h.inj x.property y.property e)⟩
  rw [nhds_induced F]
  apply le_antisymm (map_le_iff_le_comap.mp (hc.tendsto x))
  intro T hT
  change ∀ᶠ y in comap F (𝓝 (F x)), y ∈ T
  rw [eventually_comap]
  have hm : ∀ᶠ y in 𝓝 x, y ∈ T := hT
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hm
  filter_upwards [h.inverse x x.property _ hm] with z hz y he
  exact hz y y.property he y rfl

theorem presentation {s : I → A.Global} (h : A.Coordinates s U) (hs : IsStein A) :
    Presentation (onOpen A U) (fun x : U => A.tuple s x.val) where
  embedding := embedding h
  analytic x := by
    rw [show range (fun x : U => A.tuple s x.val) = A.tuple s '' (U : Set X) from
      Set.range_domRestrict (A.tuple s) (U : Set X)]
    exact h.image U le_rfl x x.property
  pull D g hg := by
    obtain ⟨t,ht⟩ := hs.calculus s (up U D) g (by rintro _ ⟨x,hx,rfl⟩; exact hg x hx)
    exact ⟨t,fun x => ht ⟨x.val.val,(up_mem U _).mpr x.property⟩⟩
  localRep p D hp t := by
    obtain ⟨g,hg,e⟩ := h.repr p p.property (up U D) ((up_mem U p).mpr hp) t
    refine ⟨g,hg,?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually e] with x hx hd
    exact hx ((up_mem U x).mpr hd)
end Oka.Grauert.SteinFactor
