module

public import ANNS.ChapterIII.SurfaceBranchSandwich

/-! # ANNS III.2.71–72. Separating a global exceptional curve from the second local branch -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}

/-- The two pointwise conditions in the definition of simple normal crossings. -/
def SimpleAt (R : LocRingSpC) (W : Set R.space) (x : R.space) : Prop :=
  NormalAt R W x ∧
    ∀ Z ∈ components R W, x ∈ Z → ∃ n, SmoothLocus.At R Z x n

theorem dense_branch (h : IsComplexSpace R) (hz : AnalyticSubset R Z)
    (hi : Components.Irreducible R Z) (he : AnalyticSubset R E) (hn : ¬ Z ⊆ E)
    (hg : Branches.Analytic R x (setGerm R x G))
    (ha : ∀ᶠ z in 𝓝 x, z ∈ Z → z ∈ E ∨ z ∈ G) :
    ∀ᶠ z in 𝓝 x, z ∈ Z → z ∈ G := by
  filter_upwards [ha.eventually_nhds,setGerm_eq.mp hg.closure] with y hy hy'
  intro hzy
  apply hy'.mp
  have hd : y ∈ closure (Z \ E) := by rwa [hi.dense h hz he hn]
  apply mem_closure_iff_nhds.mpr
  intro V hv
  obtain ⟨p,⟨hp,hp'⟩,hpz,hpe⟩ := mem_closure_iff_nhds.mp hd (V ∩ _) (inter_mem hv hy)
  exact ⟨p,hp,(hp' hpz).resolve_left hpe⟩

theorem simple_one (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (ha : NormalAt R W x) (hs : SmoothLocus.At R W x n) : SimpleAt R W x :=
  ⟨ha,fun _ hz hx => ⟨n,smooth_component h hw hz hx hs⟩⟩

/-- It suffices to know globally just one of the two local branches. -/
theorem simple_two (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (ha : NormalAt R W x) (he : AnalyticSubset R E) (hs : SmoothLocus.At R E x n)
    (hg : Branches.Analytic R x (setGerm R x G)) (ht : SmoothLocus.At R G x m)
    (hu : W =ᶠ[𝓝 x] E ∪ G) : SimpleAt R W x := by
  refine ⟨ha,?_⟩
  intro Z hz hx
  by_cases h' : Z ⊆ E
  · refine ⟨n,smooth_sandwich h hw hz hx (Branches.analytic_germ he x) hs
      (Eventually.of_forall fun _ hy => h' hy) ?_⟩
    filter_upwards [hu] with z hz' hze
    exact hz'.mpr (Or.inl hze)
  refine ⟨m,smooth_sandwich h hw hz hx hg ht
    (dense_branch h hz.1.1 hz.1.2.1 he h' hg ?_) ?_⟩
  · filter_upwards [hu] with z hz' hzz
    exact hz'.mp (hz.1.2.2 hzz)
  filter_upwards [hu] with z hz' hzg
  exact hz'.mpr (Or.inr hzg)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
