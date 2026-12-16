module

public import Oka.SteinDomains
public import Oka.DirectSections
public import Oka.IntrinsicThird

/-! Cartan A and B for the intrinsic structure sheaf of a locally analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open AnalyticSheaf Transfer Cartan
variable {S : Set V} 


open Intrinsic SiteSections Third

theorem subset_local {U : Opens S} (p : U) (s : WeakSection V S S U) :
    ∃ g : V → ℂ, AnalyticAt ℂ g p.val.val ∧
      ∀ᶠ y in 𝓝 p.val, ∀ hy : y ∈ U, scalarValue V S ⟨y,hy⟩ s = g y.val := by
  obtain ⟨f,he,hf⟩ := Intrinsic.represent V S S subset_rfl U s
  obtain ⟨g,hg,hg'⟩ := (regular_iff p.val.property).mp (hf p)
  refine ⟨g,holNear_analytic.mp hg,?_⟩
  filter_upwards [(continuous_subtypeVal.tendsto p.val).eventually hg'] with y hy h
  exact (he ⟨y,h⟩ ⟨y.property⟩).trans (hy y.property).symm

def subspace (S : Set V) : Functions S where
  R := structureOn V S
  ev := fun x => scalarValue V S x
  res := fun _ _ _ => rfl
  ext := fun h => scalar_ext V S _ _ h
  cont := by
    intro U s
    suffices Continuous (fun x : U => scalarValue V S x s) from this
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨g,hg,he⟩ := subset_local x s
    apply (hg.continuousAt.comp (f := fun y : U => y.val.val)
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt).congr
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually he] with y hy
    exact (hy y.property).symm

theorem subspace_presentation (h : ∀ p ∈ S, Second.AnalyticSetAt S p) :
    Presentation (subspace S) (Subtype.val : S → V) where
  embedding := Topology.IsEmbedding.subtypeVal
  analytic p := by rw [Subtype.range_val]; exact h p.val p.property
  pull U g hg := ⟨scalar V S U g (fun x => holNear_analytic.mpr (hg x.val x.property)),
    fun _ => rfl⟩
  localRep p U hp a := subset_local ⟨p,hp⟩ a

/-- The ambient subset is only required to be locally analytic at its own points. -/
theorem subspace_stein (h : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (hc : ∀ K, IsCompact K → IsCompact ((subspace S).hull K)) : IsStein (subspace S) :=
  (subspace_presentation h).stein hc


omit [FiniteDimensional ℂ V] in
theorem locallyClosed (h : ∀ p ∈ S, Second.AnalyticSetAt S p) : IsLocallyClosed S := by
  let O := {x | ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ S}
  have ho : IsOpen O := isOpen_setOfPred_eventually_nhds
  have he : S = O ∩ closure S := by
    ext x
    refine ⟨fun hx => ⟨?_,subset_closure hx⟩,fun hx => hx.1.self_of_nhds hx.2⟩
    obtain ⟨n,g,hg,he⟩ := h x hx
    have hc : ∀ᶠ y in 𝓝 x, ∀ j, ContinuousAt (g j) y :=
      eventually_all.mpr fun j => (hg j).eventually_analyticAt.mono fun _ hj => hj.continuousAt
    unfold O
    simp only [mem_ofPred_eq]
    filter_upwards [he.eventually_nhds,hc] with y hy hcy hs
    apply hy.self_of_nhds.mpr
    intro j
    by_contra hn
    obtain ⟨z,⟨hz,hne⟩,hzS⟩ := mem_closure_iff_nhds.mp hs _
      (hy.and ((hcy j).eventually_ne hn))
    exact hne (hz.mp hzS j)
  exact he.symm ▸ ho.isLocallyClosed.inter isClosed_closure.isLocallyClosed

theorem subspace_theoremB (h : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (hc : ∀ K, IsCompact K → IsCompact ((subspace S).hull K))
    {M : SheafOfModules.{0} (structureOn V S)} (hm : Coherent (structureOn V S) M)
    {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  let := FiniteDimensional.proper ℂ V
  let := (locallyClosed h).locallyCompactSpace
  exact (subspace_stein h hc).transportB (R := structureOn V S) (N := M) rfl hm hq

theorem subspace_theoremA (h : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (hc : ∀ K, IsCompact K → IsCompact ((subspace S).hull K))
    {M : SheafOfModules.{0} (structureOn V S)} (hm : Coherent (structureOn V S) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  let := FiniteDimensional.proper ℂ V
  let := (locallyClosed h).locallyCompactSpace
  exact (subspace_stein h hc).transportA (R := structureOn V S) (N := M) rfl hm

end Oka.Stein
