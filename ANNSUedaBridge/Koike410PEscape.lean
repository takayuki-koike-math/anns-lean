module

public import ANNSUedaBridge.Koike410PLine

/-! # ANNS V.4.10. Continuity in both directions over the section at infinity -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

theorem read_at_infinity [T2Space Y] (h : x ∈ D.U i) :
    ContinuousAt (read D i) (infinity D x) := by
  let _ := Atlas.locallyCompact (A := A)
  obtain ⟨K,k,u,v⟩ := exists_compact_subset (D.U i).isOpen h
  have h₂ : Tendsto (fun p : Total D => (coord D p).map (D.w i))
      (𝓝 (infinity D x)) (𝓝 OnePoint.infty) := by
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro F b
    let C := D.put i '' (K ×ˢ F)
    have hk : IsCompact C := (k.prod b.2).image_of_continuousOn
      (fun z hz => (D.inv i z.1 z.2 (v hz.1)).1.continuousWithinAt)
    have hv : IsOpen (OnePoint.some '' C)ᶜ :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨hk.isClosed,hk⟩
    filter_upwards [(continuous_base D).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (show base D (infinity D x) ∈ interior K from u)),
      (continuous_coord D).continuousAt.preimage_mem_nhds
        (hv.mem_nhds (show coord D (infinity D x) ∈ (OnePoint.some '' C)ᶜ from
          OnePoint.infty_notMem_image_coe))] with p hp ha
    rcases dichotomy D p with ⟨z,rfl⟩|e
    · refine Or.inl ⟨D.w i z,?_,rfl⟩
      intro hz
      have pz : D.π z ∈ K := interior_subset hp
      exact ha ⟨z,⟨(D.π z,D.w i z),⟨pz,hz⟩,D.recover i z (v pz)⟩,rfl⟩
    exact Or.inr (congrArg (fun z => (coord D z).map (D.w i)) e.symm)
  exact (continuous_base D).continuousAt.tendsto.prodMk_nhds h₂

theorem write_at_infinity [T2Space X] (h : x ∈ D.U i) :
    ContinuousAt (write D i) (x,OnePoint.infty) := by
  let _ := Atlas.locallyCompact (A := A)
  obtain ⟨K,k,u,v⟩ := exists_compact_subset (D.U i).isOpen h
  have h₁ : ContinuousAt (fun p => base D (write D i p)) (x,OnePoint.infty) := by
    refine continuousAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((D.U i).isOpen.mem_nhds h)]
      with p b using base_write b p.2
  have h₂ : Tendsto (fun p => coord D (write D i p))
      (𝓝 (x,OnePoint.infty)) (𝓝 OnePoint.infty) := by
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro C b
    let E := C ∩ D.π ⁻¹' K
    have e : IsCompact E := b.2.inter_right (k.isClosed.preimage D.reg.continuous)
    let F := D.w i '' E
    have f : IsCompact F := e.image_of_continuousOn
      (fun y hy => (D.good i y (v hy.2)).continuousAt.continuousWithinAt)
    have hv : IsOpen (OnePoint.some '' F)ᶜ :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨f.isClosed,f⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_interior.mem_nhds u),
      continuousAt_snd.preimage_mem_nhds (hv.mem_nhds OnePoint.infty_notMem_image_coe)]
      with p hp ha
    rcases p with ⟨y,z⟩
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      refine Or.inl ⟨D.put i (y,z),?_,rfl⟩
      intro hz
      have b : y ∈ K := interior_subset hp
      exact ha ⟨z,⟨_,⟨hz,show D.π (D.put i (y,z)) ∈ K by rwa [D.proj i y z (v b)]⟩,
        D.coord i y z (v b)⟩,rfl⟩
  exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
    (h₁.tendsto.prodMk_nhds h₂)

end Projective

end
end ANNS.ChapterV.Affine
