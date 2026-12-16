module

public import ANNS.ChapterI.SmoothRightInverse
public import ANNS.ChapterI.SmoothBundleExact
public import ANNS.ChapterI.ComplexRealBundle
public import Mathlib.Topology.PartitionOfUnity

/-! # ANNS II.3.108(i). Local splittings of arbitrary continuous complex bundles

In a simultaneous frame a right inverse A at p gives A(q(x)A)⁻¹ near p.
Only the model of the quotient needs to be finite dimensional.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

open Set Function TopologicalSpace Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Splitting

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]

theorem local_formula [FiniteDimensional ℂ G] (B : X → F →L[ℂ] G)
    {D₀ : Set X} (h₀ : IsOpen D₀) (hB : ContinuousOn B D₀) (p : X) (hp₀ : p ∈ D₀) (hp : Surjective (B p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ S : X → G →L[ℂ] F,
      ContinuousOn S U ∧ ∀ x ∈ U, (B x).comp (S x) = ContinuousLinearMap.id ℂ G := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  obtain ⟨a,ha⟩ := (B p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  let a₀ := a.toContinuousLinearMap
  let D := fun x ↦ (B x).comp a₀
  have hD : ContinuousOn D D₀ := hB.clm_comp continuousOn_const
  have h : (D p).IsInvertible := by
    have he : D p = ContinuousLinearMap.id ℂ G := by
      ext v
      exact congrArg (fun L : G →ₗ[ℂ] G ↦ L v) ha
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℂ G,rfl⟩
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp ((hD.continuousAt (h₀.mem_nhds hp₀)).eventually h.eventually_nhds)
  refine ⟨U ∩ D₀,ho.inter h₀,⟨hu,hp₀⟩,fun x ↦ a₀.comp (D x).inverse,?_,?_⟩
  · intro x hx
    exact (continuousAt_const.clm_comp
      (((hU hx.1).contDiffAt_map_inverse (n := 1)).continuousAt.comp (hD.continuousAt (h₀.mem_nhds hx.2)))).continuousWithinAt
  · intro x hx
    rw [← ContinuousLinearMap.comp_assoc]
    exact (hU hx.1).self_comp_inverse

abbrev total (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (b : (x : X) → V x →L[ℂ] W x) :=
  fun x ↦ (⟨x,b x⟩ : TotalSpace (F →L[ℂ] G) fun y ↦ V y →L[ℂ] W y)

def coord (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℂ G W]
    (b : (x : X) → V x →L[ℂ] W x) (p x : X) : F →L[ℂ] G :=
  ContinuousLinearMap.inCoordinates F V G W p x p x (b x)

variable {b : (x : X) → V x →L[ℂ] W x}

section
omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]

theorem coord_onto (p : X) (hp : Surjective (b p)) : Surjective (coord F G b p p) := by
  let a := trivializationAt F V p
  let c := trivializationAt G W p
  have hf := FiberBundle.mem_baseSet_trivializationAt F V p
  have hg := FiberBundle.mem_baseSet_trivializationAt G W p
  intro w
  obtain ⟨v,hv⟩ := hp (c.symmL ℂ p w)
  refine ⟨a.continuousLinearMapAt ℂ p v,?_⟩
  change c.continuousLinearMapAt ℂ p (b p (a.symmL ℂ p (a.continuousLinearMapAt ℂ p v))) = w
  rw [a.symmL_continuousLinearMapAt hf,hv,c.continuousLinearMapAt_symmL hg]

theorem coord_right {S : (x : X) → W x →L[ℂ] V x} {p x : X}
    (hf : x ∈ (trivializationAt F V p).baseSet)
    (hg : x ∈ (trivializationAt G W p).baseSet)
    (he : (coord F G b p x).comp (coord G F S p x) = ContinuousLinearMap.id ℂ G) :
    ∀ w, b x (S x w) = w := by
  intro w
  let a := trivializationAt F V p
  let c := trivializationAt G W p
  have h := congrArg (fun L : G →L[ℂ] G ↦ L (c.continuousLinearMapAt ℂ x w)) he
  change c.continuousLinearMapAt ℂ x (b x (a.symmL ℂ x (a.continuousLinearMapAt ℂ x
    (S x (c.symmL ℂ x (c.continuousLinearMapAt ℂ x w)))))) = c.continuousLinearMapAt ℂ x w at h
  rw [c.symmL_continuousLinearMapAt hg,a.symmL_continuousLinearMapAt hf] at h
  exact (c.symmL_continuousLinearMapAt (R := ℂ) hg _).symm.trans
    ((congrArg (c.symmL ℂ x) h).trans (c.symmL_continuousLinearMapAt hg _))

end

theorem local_splitting [FiniteDimensional ℂ G] (hb : Continuous (total F G b))
    (p : X) (hp : Surjective (b p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ S : (x : X) → W x →L[ℂ] V x,
      ContinuousOn (total G F S) U ∧ ∀ x ∈ U, ∀ w, b x (S x w) = w := by
  let K := trivializationAt (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x) p
  let L := trivializationAt (G →L[ℂ] F) (fun x ↦ W x →L[ℂ] V x) p
  have hB : ContinuousOn (coord F G b p) K.baseSet :=
    (K.continuousOn.comp hb.continuousOn (fun _ hx ↦ K.mem_source.mpr hx)).snd
  obtain ⟨U,ho,hpU,M,hM,h⟩ := local_formula (coord F G b p) K.open_baseSet hB p
    (FiberBundle.mem_baseSet_trivializationAt _ _ p) (coord_onto (F := F) (G := G) p hp)
  let S := fun x ↦ L.symm x (M x)
  refine ⟨U ∩ L.baseSet,ho.inter L.open_baseSet,⟨hpU,FiberBundle.mem_baseSet_trivializationAt _ _ p⟩,
    S,?_,?_⟩
  · exact L.continuousOn_symm.comp (continuousOn_id.prodMk (hM.mono inter_subset_left))
      (fun _ hx ↦ ⟨hx.2,mem_univ _⟩)
  · intro x hx
    have e : coord G F S p x = M x := congrArg Prod.snd (L.apply_mk_symm hx.2 (M x))
    exact coord_right hx.2.2 hx.2.1 (by rw [e]; exact h x hx.1)

end ANNS.ChapterII.Splitting
