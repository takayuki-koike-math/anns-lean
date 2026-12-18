module

public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.BranchRemainder

/-! # ANNS III.2.45. Every branch has a connected regular piece of its own dimension -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

open Branches SmoothLocus

theorem branch_piece (h : IsComplexSpace R) {Q : SetGerm R p}
    (hc : Branches.Component R p ⊤ Q) {N : Set R.space} (hN : N ∈ 𝓝 p) :
    ∃ C : Set R.space, IsConnected C ∧ C ⊆ N ∧ C ⊆ regularSet R ∧
      (∀ y ∈ C, Dimension.localDim R y = Dimension.ofGerm R p Q) ∧ p ∈ closure C ∧
        setGerm R p (closure C) = Q := by
  obtain ⟨A,B,rfl,ha,hb,han,hn,hU⟩ := hc.representatives h
  obtain ⟨m,hm⟩ := hc.1.finite_dimension h
  obtain ⟨V,C,ho,hp,hv,he,hc',hd,hz⟩ := regular_basis h hc.1 hm han hn _ (inter_mem hU hN)
  have reg (y : R.space) (hy : y ∈ C) : At R univ y m := by
    apply (SmoothLocus.congr (A := A) _).mp (hz hy).2
    filter_upwards [ho.mem_nhds (hc' hy).2,hb.isOpen_compl.mem_nhds (hz hy).1] with z hw hn'
    exact ⟨fun _ ↦ trivial,fun _ ↦ (hv hw).1.resolve_right hn'⟩
  refine ⟨C,he,fun _ hy ↦ (hv (hc' hy).2).2,
    fun _ hy ↦ (regular_iff h).mpr ⟨m,reg _ hy⟩,fun _ hy ↦ (dimension_at h (reg _ hy)).trans hm.symm,
    hd ⟨hc.1.mem h,hp⟩,setGerm_eq.mpr ?_⟩
  have hsub : closure C ⊆ A := closure_minimal (hc'.trans inter_subset_left) ha
  filter_upwards [ho.mem_nhds hp] with z hv'
  exact ⟨@hsub z,fun hy ↦ hd ⟨hy,hv'⟩⟩

theorem regularSet_dense (h : IsComplexSpace R) : Dense (regularSet R) := by
  intro p
  obtain ⟨Q,hq,_⟩ := (Dimension.component_max h p).1
  obtain ⟨C,_,_,hc,_,hp,_⟩ := branch_piece h hq univ_mem
  exact closure_mono hc hp

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
