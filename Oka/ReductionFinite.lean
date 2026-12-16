module

public import Oka.LocalGeneration

/-! Finite generation of the ideal times a finite module, and of the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


theorem part_finite (hM : M.IsFiniteType) : (D.part M).IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hu,I,fi,g,hg⟩ := generating hM p
  obtain ⟨V,hv,J,fj,a,ha,h⟩ := D.finite p
  let Y := U ⊓ V
  let r : Y ≤ U := inf_le_left
  let l : Y ≤ V := inf_le_right
  let s : J × I → Sec (D.part M) Y := fun z =>
    ⟨ρ R l (a z.1) • rst M r (g z.2),show D.member _ from by
      intro x hx
      refine ⟨_,le_rfl,hx,?_⟩
      rw [rst_id]
      have ez : D.map Y (ρ R l (a z.1)) = 0 := by
        rw [D.map_res,show D.map V (a z.1) = 0 from ha _,map_zero]
      exact Submodule.subset_span ⟨_,ez,_,rfl⟩⟩
  let t (z : J × I) := (s z).val
  refine ⟨Y,⟨hu,hv⟩,J × I,inferInstance,s,?_⟩
  intro W i u x hx
  obtain ⟨Z,k,hz,hm⟩ := (show D.member u.val from u.property) x hx
  have aux : ∀ v ∈ D.raw M Z, v ∈ nearSpan M t (k.trans i) x hz := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,y,rfl⟩
    obtain ⟨B,j,hB,c,hc⟩ := h ((k.trans i).trans l) b hb x hz
    obtain ⟨T,o,hT,e,he⟩ := hg.expand (((j.trans k).trans i).trans r) (rst M j y) x hB
    refine ⟨T,o.trans j,hT,?_⟩
    have ec := congrArg (ρ R o) hc
    simp only [map_sum,map_mul,Transfer.rr] at ec
    rw [rst_rst] at he
    rw [rst_smul,← ec,← he,Finset.sum_smul]
    apply Submodule.sum_mem
    intro a' _
    rw [Finset.smul_sum]
    apply Submodule.sum_mem
    intro b' _
    rw [← mul_smul,D.comm _ (e b'),mul_smul,mul_smul]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(a',b'),?_⟩
    change rst M _ (ρ R l (a a') • rst M r (g b')) = _
    rw [rst_smul,rst_rst,Transfer.rr]
  obtain ⟨T,j,ht,he⟩ := aux _ hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp he
  refine ⟨T,j.trans k,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c,?_⟩⟩
  apply Subtype.ext
  rw [rst_rst] at hc
  change (∑ z, c z • rst (D.part M) _ (s z)).val = _
  rw [Submodule.coe_sum]
  exact hc

theorem part_coherent (hM : Coherent R M) : Coherent R (D.part M) :=
  coherent_of_mono R (D.inc M) (D.part_finite hM.1) hM

theorem graded_finite (hM : M.IsFiniteType) : (D.graded M).IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hu,I,fi,g,hg⟩ := generating hM p
  refine ⟨U,hu,I,fi,fun i => D.q M U (g i),?_⟩
  intro W i s x hx
  obtain ⟨V,j,hv,t,ht⟩ := D.q_lift s x hx
  obtain ⟨T,k,hT,b,hb⟩ := hg.expand (j.trans i) t x hv
  refine ⟨T,k.trans j,hT,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨fun l => D.map T (b l),?_⟩⟩
  have he := congrArg (D.q M T) hb
  simpa only [map_sum,D.q_smul,D.q_res,ht,rst_rst] using he

end Oka.Stein.Thickening
