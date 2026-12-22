module

public import ANNS.ChapterIII.SectionSource
public import Oka.AnalyticSpaceCoordinatesChart
public import Oka.PolydiscCoordinates

/-! # III.2.166. The local coefficient topologies are the compact-open ones -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1230000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

open Montel

theorem scalar_unique {Z : Type} [TopologicalSpace Z] {A : Functions Z} (D : Opens Z)
    (c d : Charts.Context A) :
    (c.S D).metric.toUniformSpace.toTopologicalSpace =
      (d.S D).metric.toUniformSpace.toTopologicalSpace := by
  have h (c d : Charts.Context A) :
      (c.S D).metric.toUniformSpace.toTopologicalSpace ≤
        (d.S D).metric.toUniformSpace.toTopologicalSpace := by
    apply (@continuous_id_iff_le (Coeff A.R D) _ _).mp
    exact @Charts.test_cont Z _ A D d _ _ (c.S D) (AddMonoidHom.id _) (c.eval (U := D))
  exact le_antisymm (h c d) (h d c)

/-- Restriction to the compact subsets with the sup norms realizes the chosen topology. -/
theorem compact_open (P : Ambient) (sm : Smooth P.A) (D : Opens P) :
    Topology.IsClosedEmbedding (samples P.A D) := by
  change @Topology.IsClosedEmbedding _ _
    (P.charts.S D).metric.toUniformSpace.toTopologicalSpace _ (samples P.A D)
  rw [scalar_unique D P.charts (Charts.ofSmooth sm)]
  exact hol_emb sm D

section Domain

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {D : Opens F} {A : Functions D} (p : Stein.Presentation A (Subtype.val : D → F))
include p

theorem domain_regular (U : Opens D) (g : U → ℂ) :
    regular A U g ↔ regular (manifold F D) U g := by
  constructor
  · rintro ⟨s,rfl⟩
    let j (x : U) := x.val.val
    have e : Topology.IsOpenEmbedding j :=
      D.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal
    let w := Function.extend j (value A U s) (fun _ ↦ 0)
    have hw (x : U) : w (j x) = value A U s x := e.injective.extend_apply _ _ _
    refine ⟨sectionOfAnalytic D U w ?_, funext hw⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨f,hf,he⟩ := p.localRep x U hx s
    apply hf.congr
    change f =ᶠ[𝓝 (j ⟨x,hx⟩)] w
    rw [← e.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [((continuous_subtypeVal (p := (· ∈ U))).tendsto ⟨x,hx⟩).eventually he] with y hy
    exact (hy y.property).symm.trans (hw y).symm
  · rintro ⟨s,rfl⟩
    obtain ⟨a,ha⟩ := p.pull U (functionOfSection D U (E := F) s)
      (fun x hx ↦ functionOfSection_analytic D U s _ ⟨x,hx,rfl⟩)
    exact ⟨a,funext fun x ↦ (ha x).trans (functionOfSection_value D U s x)⟩

theorem domain_smooth : Smooth A := by
  intro U
  obtain ⟨c⟩ := Poly.smooth D U
  refine ⟨⟨c.n,c.r,c.pos,c.φ,c.centre,c.cont,c.openAt,?_,?_⟩⟩
  · intro s x
    obtain ⟨a,e⟩ := (domain_regular p U _).mp ⟨s,rfl⟩
    rw [← e]
    exact c.forward a x
  · intro g hg
    exact (domain_regular p U g).mpr (c.backward g hg)

end Domain

theorem affine_open_smooth (W : Opens (Coordinates.space I)) :
    Smooth (OpenPart.space W).A :=
  Locality.sub_smooth (domain_smooth (D := ⊤) (SteinFactor.euclidean I)) W

end ANNS.ChapterIII.SectionTopology

