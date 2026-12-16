module

public import Oka.GrauertManifold
public import Oka.SteinSubspaces

/-! Concrete proper maps of embedded reduced analytic spaces. The analytic map is specified locally by ambient holomorphic extensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {i : X → V} {j : Y → W}


theorem embeddings (h : Presentation A i) : LocalEmbeddings A := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  let U : Opens X := ⊤
  let u (x : U) := e (i x.val)
  intro p
  refine ⟨U,trivial,_,u,e.toHomeomorph.isEmbedding.comp (h.embedding.comp
    Topology.IsEmbedding.subtypeVal),?_,?_,?_⟩
  · intro x
    obtain ⟨n,g,hg,he⟩ := h.analytic x.val
    refine ⟨n,fun r => g r ∘ e.symm,fun r =>
      (hg r).comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    have ht : Tendsto e.symm (𝓝 (u x)) (𝓝 (i x.val)) := by
      simpa only [u,e.symm_apply_apply] using e.symm.continuous.tendsto (u x)
    filter_upwards [ht.eventually he] with y hy
    rw [← show (∀ r, (g r ∘ e.symm) y = 0) = (∀ r, g r (e.symm y) = 0) from rfl] at hy
    rw [← hy]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,(e.symm_apply_apply _).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨⟨z,trivial⟩,(congrArg e hz).trans (e.apply_symm_apply _)⟩
  · intro D g hg
    obtain ⟨a,ha⟩ := h.pull (Open.up U D) (g ∘ e) (by
      rintro _ ⟨x,hx,rfl⟩
      exact (hg x hx).comp_of_eq (e.analyticAt _) rfl)
    exact ⟨a,fun x => ha ⟨x.val.val,(Open.up_mem U x.val).mpr x.property⟩⟩
  · intro x D hx a
    obtain ⟨g,hg,he⟩ := h.localRep x.val (Open.up U D) ((Open.up_mem _ _).mpr hx) a
    refine ⟨g ∘ e.symm,hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually he] with y hy hD
    simp only [Function.comp_apply,u,e.symm_apply_apply]
    exact hy ((Open.up_mem U y).mpr hD)

def AmbientHolomorphic (i : X → V) (j : Y → W) (u : X → Y) :=
  ∀ x, ∃ F : V → W, AnalyticAt ℂ F (i x) ∧ ∀ᶠ y in 𝓝 x, F (i y) = j (u y)

def embeddedMap (a : Presentation A i) (b : Presentation B j)
    {u : X → Y} (h : AmbientHolomorphic i j u) (hu : Continuous u) :
    Map A B (TopCat.ofHom ⟨u,hu⟩) := by
  apply Map.ofPull
  intro D s
  let L : Opens X := ⟨u ⁻¹' D,D.isOpen.preimage hu⟩
  let w (x : X) := if hx : u x ∈ D then B.ev ⟨u x,hx⟩ s else 0
  suffices ∃ t : Coeff A.R L, ∀ y : L, A.ev y t = w y by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,fun x => (ht x).trans (dite_eq_left x.property)⟩
  apply A.glue
  intro x hx
  obtain ⟨F,hF,e⟩ := h x
  obtain ⟨g,hg,hg'⟩ := b.localRep (u x) D hx s
  have hv := hg.comp_of_eq hF e.self_of_nhds
  obtain ⟨P,hP,ho,hxP⟩ := mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 x, y ∈ L from L.isOpen.mem_nhds hx).and
    (e.and (((hu.tendsto x).eventually hg').and
      ((a.embedding.continuous.tendsto x).eventually hv.eventually_analyticAt))))
  let O : Opens X := ⟨P,ho⟩
  obtain ⟨t,ht⟩ := a.pull O (g ∘ F) (fun _ hy => (hP hy).2.2.2)
  refine ⟨O,fun _ hy => (hP hy).1,hxP,t,fun y => ?_⟩
  obtain ⟨hy,ey,gy,_⟩ := hP y.property
  unfold w
  rw [ht,Function.comp_apply,ey,dite_eq_left (show u y ∈ D from hy)]
  exact (gy hy).symm


open Intrinsic
variable {S : Set V} {T : Set W} {u : S → T}

/-- A function on an embedded analytic set is holomorphic when it locally
agrees with an ambient holomorphic map. No global extension is needed. -/
abbrev OnSets (u : S → T) := AmbientHolomorphic Subtype.val Subtype.val u

def setMap (hs : ∀ p ∈ S, Second.AnalyticSetAt S p) (ht : ∀ p ∈ T, Second.AnalyticSetAt T p)
    (h : OnSets u) (hu : Continuous u) :=
  embeddedMap (subspace_presentation hs) (subspace_presentation ht) h hu

/-- Arbitrary proper holomorphic maps of locally analytic subsets of
finite-dimensional complex normed spaces, with the intrinsic structure sheaves. -/
theorem proper_subsets (hs : ∀ p ∈ S, Second.AnalyticSetAt S p)
    (ht : ∀ p ∈ T, Second.AnalyticSetAt T p) (h : OnSets u) (hu : IsProperMap u)
    {M : SheafOfModules.{0} (structureOn V S)} (hM : Coherent _ M) (q : ℕ) :
    Coherent (structureOn W T)
      (((direct (setMap hs ht h hu.continuous).ringMap).rightDerived q).obj M) := by
  let _ := (Stein.locallyClosed hs).locallyCompactSpace
  let _ := (Stein.locallyClosed ht).locallyCompactSpace
  exact proper_local (setMap hs ht h hu.continuous) (embeddings (subspace_presentation hs))
    (embeddings (subspace_presentation ht)) hu hM q

end Oka.Grauert
