module

public import ANNS.ChapterIII.StrictChartSmooth
public import ANNS.ChapterIII.StrictGermPerturb

/-! # ANNS III.2.85. A uniform bound on a compact support by the tube lemma, with no dimension or compactness hypothesis on the manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict

def perturb (u : X → WithBot ℝ) (r : X → ℝ) (t : ℝ) (x : X) : WithBot ℝ :=
  u x + ((t * r x : ℝ) : WithBot ℝ)

theorem PshAt.congr (hu : A.PshAt u x) (he : u =ᶠ[𝓝 x] w) : A.PshAt w x := by
  obtain ⟨D,ho,hx,hp⟩ := hu
  obtain ⟨V,hv,hV,hm⟩ := _root_.mem_nhds_iff.mp (((A.chart x).e.tendsto_symm
    (A.mem x)).eventually he)
  exact ⟨D ∩ V,ho.inter hV,⟨hx,hm⟩,(hp.mono inter_subset_left).congr
    (ho.inter hV) (fun _ hy ↦ hv hy.2)⟩

theorem StrictPshAt.near (hu : A.StrictPshAt u x) (hr : A.RealCAt 2 r x) :
    {p : X × ℝ | A.PshAt (perturb u r p.2) p.1} ∈ 𝓝 (x,0) := by
  let a := A.chart x
  obtain ⟨V,hv,hx,δ,hδ,hp⟩ := StrictAt.perturb hu hr
  apply mem_nhds_prod_iff.mpr
  refine ⟨a.e.source ∩ a.e ⁻¹' V,inter_mem (a.e.open_source.mem_nhds (A.mem x))
    (a.e.continuousAt (A.mem x) (hv.mem_nhds hx)),ball (0:ℝ) δ,ball_mem_nhds _ hδ,?_⟩
  rintro ⟨y,t⟩ ⟨⟨hy,hy'⟩,ht⟩
  rw [mem_ball,Real.dist_eq,sub_zero] at ht
  exact (psh_iff (A.admits_chart x) hy).mpr ⟨V,hv,hy',hp t ht⟩

theorem StrictPshOn.perturb_compact (hu : A.StrictPshOn u U)
    (hr : A.RealCOn 2 r U) (hc : HasCompactSupport r) (hs : tsupport r ⊆ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), A.PshOn (perturb u r t) U := by
  let S := {p : X × ℝ | A.PshAt (perturb u r p.2) p.1}
  have h : tsupport r ×ˢ {(0:ℝ)} ⊆ interior S := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((hu _ (hs hy)).near (hr _ (hs hy)))
  obtain ⟨W,T,_,ho,hw,ht,hst⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior h
  filter_upwards [ho.mem_nhds (ht (mem_singleton (0:ℝ)))] with t hT
  intro y hy
  by_cases h' : y ∈ tsupport r
  · exact (interior_subset (s := S)) (hst (a := (y,t)) ⟨hw h',hT⟩)
  apply (hu.psh y hy).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h'] with z hz
  simp [perturb,hz]

end Atlas

end ANNS.ChapterIII.ComplexGeometry
