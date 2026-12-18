module

public import Oka.SteinFactorBasis
public import Oka.SteinSubspaces

/-! Analytic presentations imply local compactness and give second countable open neighbourhoods without global countability assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}

theorem Atlas.presentations (a : Atlas A) : LocalEmbeddings A :=
  SteinFactor.embeddings_of_cover fun x => by
    obtain ⟨U,_,h,k⟩ := a x ⊤ trivial
    exact ⟨U,h,k⟩

theorem LocalEmbeddings.locallyCompact (a : LocalEmbeddings A) : LocallyCompactSpace X := by
  constructor
  intro x O hO
  obtain ⟨U,h,d,f,e⟩ := a x
  let y : U := ⟨x,h⟩
  have closed : IsLocallyClosed (Set.range f) := Stein.locallyClosed (by
    rintro _ ⟨p,rfl⟩
    exact e.analytic p)
  let _ : LocallyCompactSpace U :=
    e.embedding.toHomeomorph.locallyCompactSpace_iff.mpr closed.locallyCompactSpace
  obtain ⟨K,u,i,c⟩ := LocallyCompactSpace.local_compact_nhds y
    (Subtype.val ⁻¹' O) ((continuous_subtypeVal.tendsto y) hO)
  exact ⟨Subtype.val '' K,
    (U.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds (x := y)).mpr u,
    Set.image_subset_iff.mpr i,c.image continuous_subtypeVal⟩

theorem Atlas.locallyCompact (a : Atlas A) : LocallyCompactSpace X :=
  a.presentations.locallyCompact

theorem Atlas.countable_near (a : Atlas A) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ SecondCountableTopology U := by
  obtain ⟨U,h,d,f,e⟩ := a.presentations x
  exact ⟨U,h,e.embedding.secondCountableTopology⟩

theorem LocalEmbeddings.atlas_of_local (a : LocalEmbeddings A) : Atlas A :=
  let _ := a.locallyCompact
  a.atlas

theorem atlas_iff_local : Atlas A ↔ LocalEmbeddings A :=
  ⟨Atlas.presentations,LocalEmbeddings.atlas_of_local⟩
end Oka.Grauert
