module

public import Oka.CoordinateEquations
public import Oka.FiniteModelAtlas

/-! Regular parameters on an arbitrary finite-dimensional complex manifold, using the actual chart and the ordinary holomorphic structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence Stein.Open LocalAdic Locality
variable {Y : Type} [TopologicalSpace Y] (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
variable (D : Opens Y) (p : D)

def domain : Opens D :=
  ⟨Subtype.val ⁻¹' (chartAt E p.val).source,
    (chartAt E p.val).open_source.preimage continuous_subtypeVal⟩

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] in
theorem mem_domain : p ∈ domain E D p := mem_chart_source E p.val

def chart : Patch (onOpen (manifold E D) (domain E D p))
    (Fin (Module.finrank ℂ E)) := by
  let e := chartAt E p.val
  let L := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let k (x : domain E D p) : e.source := ⟨x.val.val,x.property⟩
  have emb : Topology.IsOpenEmbedding k := by
    apply (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff k).mp
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp (domain E D p).isOpen.isOpenEmbedding_subtypeVal
  exact ⟨_,presentation_equiv (chart_presentation E p.val D (domain E D p) (fun _ hx => hx)) L,
    L.toHomeomorph.isOpenMap.comp (e.isOpenEmbedding_restrict.comp emb).isOpenMap⟩

def manifoldFamily : LocalBase.Family (unthick (manifold E D)) where
  equations y := equations (mem_domain E D y) (chart E D y)
  only y := isolated (mem_domain E D y) (chart E D y)
  regular y := regular_system (mem_domain E D y) (chart E D y)

theorem parameter_count :
    ((manifoldFamily E D).equations p).list.length = Module.finrank ℂ E :=
  (length_eq (mem_domain E D p) (chart E D p)).trans (Fintype.card_fin _)

theorem parameter_count_fin {n : ℕ} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (Fin n → ℂ) Z] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Z]
    (V : Opens Z) (z : V) :
    ((manifoldFamily (Fin n → ℂ) V).equations z).list.length = n := by
  rw [parameter_count,Module.finrank_pi,Fintype.card_fin]
end Oka.Grauert.Coordinate
