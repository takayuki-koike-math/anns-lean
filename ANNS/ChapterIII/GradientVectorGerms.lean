module

public import ANNS.ChapterIII.GradientGermDifference
public import ANNS.ChapterIII.VectorSpaceAtlas

/-! # ANNS III.2.57. Analytic set germs in finite-dimensional normed spaces and their smooth test maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ComplexGeometry.AnalyticGeometry AnalyticGeometry.Branches
open AnalyticGeometry.Dimension LocRingSpC
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {A B D : Set R.space} {n m : ℕ}

open Oka.Second
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z W : Set E}

theorem via_iff (e : E ≃L[ℂ] H n) :
    (Atlas.via e).Good F p ↔ AnalyticAt ℂ F p := by
  refine ⟨fun h => ?_,fun h => (Atlas.via_good e p).postcomp h⟩
  have hf : AnalyticAt ℂ (F ∘ e.symm) (e p) := h
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    hf.comp (e.analyticAt p)

theorem in_vector (e : E ≃L[ℂ] H n) (Z : Set E) (p : E) :
    Analytic (Atlas.via e).object p (setGerm (Atlas.via e).object p Z) ↔
      AnalyticSetAt Z p := by
  let a := Atlas.via e
  rw [equations_iff]
  constructor
  · rintro ⟨W,hp,k,s,he⟩
    refine ⟨k,fun i => Atlas.extend (A := a) (W := W) (s i),
      fun i => (via_iff e).mp (Atlas.extend_good (s i) hp),?_⟩
    filter_upwards [W.isOpen.mem_nhds hp] with x hx
    refine (he ⟨x,hx⟩).trans (forall_congr' fun i => ?_)
    exact iff_of_eq (congrArg (· = 0) ((Atlas.value (A := a) (s i) ⟨x,hx⟩).trans
      (Atlas.extend_eq (s i) ⟨x,hx⟩).symm))
  rintro ⟨k,f,hf,he⟩
  obtain ⟨T,ht,ho,hp⟩ := mem_nhds_iff.mp
    ((Filter.eventually_all.mpr fun i => (hf i).eventually_analyticAt).and he)
  let W : Opens E := ⟨T,ho⟩
  let s (i : Fin k) := a.ofGood W (f i) (fun _ hy => (via_iff e).mpr ((ht hy).1 i))
  refine ⟨W,hp,k,s,fun y => (ht y.property).2.trans (forall_congr' fun i => ?_)⟩
  exact iff_of_eq (congrArg (· = 0) (Atlas.value (A := a) (s i) y).symm)

variable [FiniteDimensional ℂ E]

def basis (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    E ≃L[ℂ] H (Module.finrank ℂ E) :=
  (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv

theorem closure_difference (ha : AnalyticSetAt Z p) (hb : AnalyticSetAt W p) :
    AnalyticSetAt (closure (Z \ W)) p := by
  let e := basis E
  exact (in_vector e _ p).mp (difference (example_2_31_i (Atlas.via e).manifold)
    ((in_vector e Z p).mpr ha) ((in_vector e W p).mpr hb))

theorem test_map (ha : AnalyticSetAt Z p) (hb : AnalyticSetAt W p) (hx : p ∈ W)
    (hd : p ∈ closure (Z \ W)) :
    ∃ (k : ℕ) (b : H k) (g : H k → E), AnalyticAt ℂ g b ∧ g b = p ∧
      (∀ᶠ y in 𝓝 b, g y ∈ Z) ∧ (∃ᶠ y in 𝓝 b, g y ∉ W) := by
  let e := basis E
  obtain ⟨Y,y,F,he,⟨_,hm⟩,hz,hw⟩ := smooth_witness (example_2_31_i (Atlas.via e).manifold)
    ((in_vector e Z p).mpr ha) ((in_vector e W p).mpr hb) hx hd
  obtain ⟨P,_⟩ := hm.patch
  let u : P.V → E := (P.i ≫ F).val.base
  let g : H P.dim → E := u ∘ (Atlas.subchart P.V P.center).e.symm
  have hu : (Atlas.domain P.V).Good u P.center :=
    (Atlas.via_regular e).mp (Atlas.regular_of_morphism
      (A := Atlas.domain P.V) (B := Atlas.via e) (P.i ≫ F) P.center)
  have hg (z : P.V) : g z.val = u z := congrArg u (Atlas.subchart_symm _ _ _)
  refine ⟨_,P.center.val,g,hu,(hg _).trans ((congrArg F.val.base P.atCenter).trans he),?_,?_⟩
  · filter_upwards [P.V.isOpen.mem_nhds P.center.property] with z hz'
    rw [hg ⟨z,hz'⟩]
    exact hz _
  have hc : P.center ∈ closure {z : P.V | u z ∉ W} :=
    P.immersion.base_open.isOpenMap.preimage_closure_subset_closure_preimage
      (s := {t | F.val.base t ∉ W}) (show P.i.val.base P.center ∈ _ from P.atCenter.symm ▸ hw)
  intro h
  apply mem_closure_iff_frequently.mp hc
  filter_upwards [(continuous_subtypeVal.continuousAt (x := P.center)).eventually h] with z hz'
  rwa [← hg]

end ANNS.ChapterIII.GradientGraph


