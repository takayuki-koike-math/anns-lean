module

public import Oka.AnalyticSpaceLocalMono
public import Oka.AnalyticSpaceUnitClosed
public import Oka.AnalyticSpaceLocallyClosed

/-! A local categorical monomorphism admits a neighbourhood chart as a closed analytic subspace of an open part of the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open OpenPart

theorem MonoAt.embedding {f : X ⟶ Y} (t : MonoAt f x) :
    ∃ U : Opens X, x ∈ U ∧ Mono (inclusion U ≫ f) ∧
      Topology.IsEmbedding (inclusion U ≫ f).base := by
  obtain ⟨V,h,m⟩ := t
  obtain ⟨K,k,l,u⟩ := exists_compact_subset V.isOpen h
  let U : Opens X := ⟨interior K,isOpen_interior⟩
  have b : U ≤ V := fun _ e => u (interior_subset e)
  refine ⟨U,l,MonoAt.restrict m b,?_⟩
  let g := fun z : K => f.base z.val
  have hg : Continuous g := f.base.hom.continuous.comp continuous_subtypeVal
  have i : Function.Injective g := by
    intro a c e
    have w : (⟨a.val,u a.property⟩ : V) = ⟨c.val,u c.property⟩ :=
      UnitMap.injective (inclusion V ≫ f) e
    exact Subtype.ext (congrArg (fun q : V => q.val) w)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp k
  have e : Topology.IsClosedEmbedding g :=
    .of_continuous_injective_isClosedMap hg i (fun S hS => (hS.isCompact.image hg).isClosed)
  let j : U → K := fun z => ⟨z.val,interior_subset z.property⟩
  have a : Topology.IsEmbedding j := Topology.IsEmbedding.of_comp
    (continuous_subtypeVal.subtype_mk _) (continuous_subtypeVal (p := (· ∈ K)))
    Topology.IsEmbedding.subtypeVal
  exact e.toIsEmbedding.comp a

theorem closed_of_mono_embedding (f : X ⟶ Y) [m : Mono f] (k : Topology.IsEmbedding f.base) :
    ∃ (U : Opens Y) (j : X ⟶ OpenPart.space U), ClosedImmersion j ∧
      j ≫ inclusion U = f := by
  obtain ⟨U,h⟩ := open_ambient f k
  have t (x : X) : f.base x ∈ U := ((h _).mp (Set.mem_range_self x)).1
  let j := lift U f t
  let i := inclusion U
  have g : j ≫ i = f := lift_comp U f t
  have e : i.base ∘ j.base = f.base := funext (base_apply g)
  refine ⟨U,j,(UnitMap.immersion_iff j).mpr ⟨?_,?_⟩,g⟩
  · apply Topology.IsClosedEmbedding.isProperMap
    refine ⟨Topology.IsEmbedding.of_comp j.base.hom.continuous
      i.base.hom.continuous (e.symm ▸ k),?_⟩
    have r : Set.range j.base = i.base ⁻¹' closure (Set.range f.base) := by
      ext y
      refine ⟨?_,fun p => ?_⟩
      · rintro ⟨x,rfl⟩
        exact subset_closure ⟨x,(base_apply g x).symm⟩
      obtain ⟨x,hx⟩ := (h (i.base y)).mpr ⟨y.property,p⟩
      exact ⟨x,(immersion U).embedding.injective ((base_apply g x).trans hx)⟩
    rw [r]
    exact isClosed_closure.preimage i.base.hom.continuous
  constructor
  intro W r s w
  apply (cancel_mono f).mp
  rw [← g,← Category.assoc,← Category.assoc,w]

theorem MonoAt.chart {f : X ⟶ Y} (h : MonoAt f x) :
    ∃ (U : Opens X), x ∈ U ∧ ∃ (V : Opens Y) (j : OpenPart.space U ⟶ OpenPart.space V),
      ClosedImmersion j ∧ j ≫ inclusion V = inclusion U ≫ f := by
  obtain ⟨U,t,m,e⟩ := h.embedding
  exact ⟨U,t,closed_of_mono_embedding _ e⟩
end Oka.Grauert.AnalyticSpace
