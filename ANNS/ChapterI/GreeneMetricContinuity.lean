module

public import ANNS.ChapterI.GreeneOrthonormal

/-! # Continuity of a fiberwise Hermitian metric from its coordinate entries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := Chart n) (r := r) B)
    (g : ∀ x,InnerProductSpace.Core ℂ (B x))

theorem blocks_continuous {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} {D : Z → Block r} {u v : Z → Fiber r}
    (hg : ∀ a b,ContinuousOn (fun x ↦ D x a b) s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ gramPair (D x) (u x) (v x)) s := by
  simp only [gramPair,packMatrix_apply]
  apply continuousOn_finsetSum
  intro a _
  apply ContinuousOn.mul _ ((continuous_apply a).comp_continuousOn hv)
  apply continuous_star.comp_continuousOn
  exact continuousOn_finsetSum _ fun b _ ↦
    (hg a b).mul ((continuous_apply b).comp_continuousOn hu)

theorem continuous_of_entries
    (h : ∀ j u v,ContinuousOn (fun y ↦
      let x := (C.chart j).symm y
      let L := (C.trivialization j).symmₗ ℂ x
      (g x).inner (L u) (L v)) (C.chart j).target) :
    Continuous (fun z : TotalSpace (Fiber r × Fiber r) (B ×ᵇ B) ↦
      (g z.proj).inner z.snd.1 z.snd.2) := by
  let Z := TotalSpace (Fiber r × Fiber r) (B ×ᵇ B)
  have hd := (FiberBundle.Prod.isInducing_diag (Fiber r) B (Fiber r) B).continuous
  have hb : Continuous (TotalSpace.proj : Z → M) := FiberBundle.continuous_proj _ _
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨j,hj⟩ := C.covers z.proj
  let e := C.trivialization j
  let s : Set Z := TotalSpace.proj ⁻¹' (C.chart j).source
  have he {t : Z} (ht : t ∈ s) : t.proj ∈ e.baseSet := C.source_subset j ht
  have hu : ContinuousOn (fun t : Z ↦ (e ⟨t.proj,t.snd.1⟩).2) s :=
    (e.continuousOn.comp hd.fst.continuousOn (fun _ ht ↦ e.mem_source.mpr (he ht))).snd
  have hv : ContinuousOn (fun t : Z ↦ (e ⟨t.proj,t.snd.2⟩).2) s :=
    (e.continuousOn.comp hd.snd.continuousOn (fun _ ht ↦ e.mem_source.mpr (he ht))).snd
  let D (x : M) := hermitianBlock (g x) (e.symmₗ ℂ x) 1
  have hc (a b) : ContinuousOn (fun t : Z ↦ D t.proj a b) s := by
    have hk := (h j (Pi.basisFun ℂ (Fin r) a) (Pi.basisFun ℂ (Fin r) b)).comp
      (C.chart j).continuousOn (C.chart j).mapsTo
    have hk' : ContinuousOn (fun x ↦ D x a b) (C.chart j).source := by
      apply hk.congr
      intro x hx
      refine (congrArg (fun p ↦ D p a b) ((C.chart j).left_inv hx).symm).trans ?_
      simp only [D,hermitianBlock,Complex.ofReal_one,one_mul,comp_apply,e]
    exact hk'.comp hb.continuousOn (fun _ ht ↦ ht)
  refine ContinuousOn.continuousAt (s := s) ?_ (((C.chart j).open_source.preimage hb).mem_nhds hj)
  apply (blocks_continuous hc hu hv).congr
  intro t ht
  have hm (v : B t.proj) : (e ⟨t.proj,v⟩).2 = e.linearMapAt ℂ t.proj v :=
    (congrFun (e.coe_linearMapAt_of_mem (R := ℂ) (he ht)) v).symm
  simp only [hm,D,hermitianBlock_pair,Complex.ofReal_one,one_mul,e.symmₗ_linearMapAt (he ht)]

end ANNS.GreeneWu
