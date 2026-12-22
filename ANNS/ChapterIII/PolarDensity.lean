module

public import ANNS.ChapterIII.PolarNeighborhood

/-! # ANNS III.2.93. Local witnesses give dense complements and stay nontrivial when restricted to connected opens. -/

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

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

theorem nontrivial_of_connected (hc : IsPreconnected U) (hn : ∃ y ∈ U, φ y ≠ ⊥) :
    NontrivialComponents U φ := by
  obtain ⟨z,hz,h⟩ := hn
  exact fun x hx ↦ ⟨z,hc.subset_connectedComponentIn hx subset_rfl hz,h⟩

theorem finite_window (hp : A.PshOn φ U) (ho : IsOpen U) (hn : NontrivialComponents U φ)
    (hx : x ∈ U) (hv : V ∈ 𝓝 x) : ∃ y ∈ V, φ y ≠ ⊥ :=
  ((mem_closure_iff_frequently.mp (hp.dense ho hn hx)).and_eventually
    (eventually_mem_set.mpr hv)).exists.imp (fun _ hy ↦ hy.symm)

theorem CompletePluripolar.local (he : A.CompletePluripolar E) :
    A.LocallyCompletePluripolar E := by
  obtain ⟨p,hp,hn,rfl⟩ := he
  intro x
  obtain ⟨W,ho,hc,hx,_⟩ := A.connected_nhds (x := x) univ_mem
  exact ⟨W,p,ho,hc,hx,fun y _ ↦ hp y trivial,
    finite_window hp isOpen_univ hn (mem_univ x) (ho.mem_nhds hx),fun _ _ ↦ Iff.rfl⟩

theorem Pluripolar.dense_compl (he : A.Pluripolar E) : Dense Eᶜ := by
  intro x
  obtain ⟨W,p,ho,hc,hx,hp,hn,ht⟩ := he x
  rw [_root_.mem_closure_iff]
  intro V hv hy
  obtain ⟨y,⟨hyv,hyw⟩,hy'⟩ := finite_window hp ho
    (nontrivial_of_connected hc.isPreconnected hn) hx (inter_mem (hv.mem_nhds hy) (ho.mem_nhds hx))
  exact ⟨y,hyv,fun h ↦ hy' (ht y hyw h)⟩

theorem Pluripolar.interior_empty (he : A.Pluripolar E) : interior E = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr he.dense_compl

theorem Pluripolar.no_component (he : A.Pluripolar E) (x : X) :
    ∃ y ∈ connectedComponent x, y ∉ E := by
  obtain ⟨W,ho,hc,hx,_⟩ := A.connected_nhds (x := x) univ_mem
  obtain ⟨y,hy,h⟩ := he.dense_compl.inter_open_nonempty W ho ⟨_,hx⟩
  exact ⟨y,hc.isPreconnected.subset_connectedComponent hx hy,h⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
