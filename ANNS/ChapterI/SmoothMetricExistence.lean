module

public import ANNS.ChapterI.PositiveMetricForms

/-! # I.8.5. Construction of a smooth metric by convex gluing in the bundle of forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable [FiniteDimensional ℝ F] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H X] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

theorem local_metric (p : X) :
    ∃ U ∈ 𝓝 p,∃ g : (x : X) → Bilinear V x,
      ContMDiffOn 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,Form F)) ∞
        (fun x ↦ (⟨x,g x⟩ : TotalSpace (Form F) (Bilinear V))) U ∧ ∀ x ∈ U, Good (g x) := by
  obtain ⟨f,hf⟩ := positive_exists F
  let L := trivializationAt (Form F) (Bilinear V) p
  let g (x : X) := L.symm x f
  have hh : ∀ x ∈ L.baseSet, matrixAt F g p x=f := by
    intro x hx
    have he := congrArg Prod.snd (L.apply_mk_symm hx f)
    exact he
  refine ⟨L.baseSet,L.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p),
    g,?_,fun x hx ↦ good_of_frame (F:=F) (p:=p) hx.1 (by rw [hh x hx];exact hf)⟩
  apply (L.contMDiffOn_section_baseSet_iff (IB:=𝓘(ℝ,H)) (B:=X) (F:=Form F)
    (E:=Bilinear V) (s:=g)).mpr
  exact (contMDiffOn_const (c:=f)).congr (fun x hx ↦ hh x hx)

variable [FiniteDimensional ℝ H] [IsManifold 𝓘(ℝ,H) ∞ X] [T2Space X] [SigmaCompactSpace X]

theorem metric_exists : Nonempty (Metric H F V) := by
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ,H)
    (F_fiber:=Form F) (n:=⊤) (Bilinear V)
    (fun x ↦ {g : Bilinear V x | Good g}) good_convex (local_metric (H:=H) (F:=F))
  exact ⟨⟨fun x ↦ s x,fun x ↦ (hs x).1,fun x ↦ (hs x).2,
    fun x ↦ bundle_unit_bounded F (g:=fun y ↦ s y) (hs x),s.contMDiff⟩⟩

end ANNS.OrthogonalSplitting
