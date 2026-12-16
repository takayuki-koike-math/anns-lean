module

public import Oka.AnalyticAtlas
public import Oka.MontelManifold
public import Oka.CompactGrauert

/-! Chart presentations and the absolute direct image theorem for the ordinary
structure sheaf of a compact complex manifold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Metric
variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]


theorem manifold_embeddings (D : Opens X) :
    LocalEmbeddings (manifold (Fin d → ℂ) D) := by
  intro p
  let e := chartAt (Fin d → ℂ) p.val
  let U : Opens D := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  let u (q : U) := e q.val.val
  let k (q : U) : e.source := ⟨q.val.val,q.property⟩
  have emb : Topology.IsOpenEmbedding k := by
    apply (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff k).mp
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal
  have he : Topology.IsOpenEmbedding u := e.isOpenEmbedding_restrict.comp emb
  refine ⟨U,mem_chart_source _ _,d,u,he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ => rfl,fun _ => hz⟩
  · intro V g hg
    let W := Open.up U V
    have hm : ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ) ∞ e e.source :=
      contMDiffOn_chart
    have hh : ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ) ∞ (g ∘ e) (ambientOpen D W) := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr (hg x hx).contDiffAt).comp x.val.val (f := e)
        (hm.contMDiffAt (e.open_source.mem_nhds x.property))).contMDiffWithinAt
    exact ⟨sectionOfFunction D W (g ∘ e) hh,fun _ => rfl⟩
  · intro x V hx a
    let W := Open.up U V
    let g := functionOfSection D W (E := Fin d → ℂ) a
    have hm : HolNear (Fin d → ℂ) g x.val.val :=
      holNear_section D W a _ ⟨_,(Open.up_mem U x).mpr hx,rfl⟩
    have hsrc : x.val.val ∈ e.source := x.property
    refine ⟨g ∘ e.symm,in_coordinates hsrc hm,Eventually.of_forall fun y hy => ?_⟩
    change _ = g (e.symm (e y.val.val))
    rw [e.left_inv (show y.val.val ∈ e.source from y.property)]
    exact (functionOfSection_value D W (E := Fin d → ℂ) a
      ⟨y.val,(Open.up_mem U y).mpr hy⟩).symm

theorem manifold_atlas (D : Opens X) : Atlas (manifold (Fin d → ℂ) D) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact (manifold_embeddings D).atlas

theorem Compact.manifold_coherent {D : Opens X} [T2Space X] [CompactSpace D]
    [SecondCountableTopology D] {Y : Type} [TopologicalSpace Y] [Subsingleton Y] [Nonempty Y]
    {B : Functions Y} {f : TopCat.of D ⟶ TopCat.of Y}
    (g : Map (manifold (Fin d → ℂ) D) B f) (b : B.Calculus) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj
      (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D))) :=
  Compact.structure_coherent (Montel.smooth D) g (manifold_atlas D) b q

end Oka.Grauert
