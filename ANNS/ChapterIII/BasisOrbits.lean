module

public import ANNS.ChapterIII.BasisRelabel

/-! # The local homeomorphism property for a free relabeling action. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
open QuotientBasis
variable {Z : Type} [TopologicalSpace Z] {V : Opens (I → Z)}
    {B : J → Opens Z}

variable {W : Type} [TopologicalSpace W] {m : V → W} {G : Subgroup (Equiv.Perm I)}

/-- The action is free on this open set. A group permuting colors may
act freely even when some of the other labels coincide. -/
def Free (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) : Prop :=
  ∀ x : V, ∀ π ∈ G, x.val ∘ π = x.val → π = 1

theorem free_of_distinct (h : ∀ x : V, Injective x.val) : Free G V := by
  intro x π _ e
  exact Equiv.ext fun i => h x (congrFun e i)

namespace Relabel
variable (Q : Relabel G V m)
include Q

variable [Finite I] [T2Space Z]
omit [TopologicalSpace W] in
theorem locally_injective (hf : Free G V) : IsLocallyInjective m := by
  intro x
  have h : ∀ᶠ p : V × V in 𝓝 (x,x), ∀ π ∈ G,
      p.1.val ∘ π = p.2.val → p.1 = p.2 := by
    apply (Set.toFinite (G : Set (Equiv.Perm I))).eventually_all.mpr
    intro π hπ
    by_cases he : π = 1
    · subst π
      exact Eventually.of_forall fun _ e => Subtype.ext e
    have ho := isOpen_ne_fun ((Q.continuous π hπ).comp ((continuous_fst : Continuous (Prod.fst : V × V → V)))) continuous_snd
    filter_upwards [ho.eventually_mem (show Q.permute π hπ x ≠ x from
      fun e => he (hf x π hπ (congrArg Subtype.val e)))] with p hp e
    exact (hp (Subtype.ext e)).elim
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,P,hP,hm⟩ := mem_prod_iff.mp h
  refine ⟨interior (U ∩ P),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hU hP),?_⟩
  intro u hu v hv huv
  obtain ⟨π,hπ,he⟩ := (Q.orbit u v).mp huv
  exact hm (a:=(u,v)) ⟨(interior_subset hu).1,(interior_subset hv).2⟩ π hπ he

theorem local_homeo (hf : Free G V) (hc : Continuous m) (ho : IsOpenMap m) :
    IsLocalHomeomorph m := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hu,hx,he⟩ := Q.locally_injective hf x
  refine ⟨U,hu.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtypeVal) (injOn_iff_injective.mp he) (ho.comp hu.isOpenMap_subtypeVal)⟩

end Relabel
end Configuration

end ANNS.ChapterIII.SteinCover.Basis
