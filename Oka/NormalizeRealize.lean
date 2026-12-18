module

public import Oka.NormalizeEmbedding

/-! Turn a germ model into an open presentation of the actual structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

theorem presentation_of_param (h : ∀ x : U, Param A Z u v x) :
    Presentation (onOpen A U) (fun y : U => u y) where
  embedding := param_embedding h
  analytic := param_analytic h
  pull D g hg := by
    apply Normalize.glue (f := (g ∘ u) ∘ Subtype.val)
    exact fun x hx => hol_onOpen.mpr (((h x).represent _).mpr ⟨g,hg x hx,EventuallyEq.rfl⟩)
  localRep x D hx a := by
    have e : x.val ∈ Stein.Open.up U D := (Stein.Open.up_mem U x).mpr hx
    obtain ⟨g,hg,t⟩ := ((h x).represent _).mp (sectionFn_hol (A := A) a e)
    refine ⟨g,hg,?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually t] with y hy h
    exact (sectionFn_apply (A := A) a ((Stein.Open.up_mem U y).mpr h)).symm.trans hy

theorem Model.presentation (m : Model A Z u v p) :
    ∃ U : Opens X, p ∈ U ∧ Presentation (onOpen A U) (fun y : U => u y) := by
  obtain ⟨s,hs,ho,hp⟩ := mem_nhds_iff.mp m
  exact ⟨⟨s,ho⟩,hp,presentation_of_param (U := ⟨s,ho⟩) fun x => hs x.property⟩
end Oka.Grauert.Normalize
