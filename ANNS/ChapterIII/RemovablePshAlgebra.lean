module

public import ANNS.ChapterIII.AnalyticPluripolar
public import ANNS.ChapterIII.PshSliceSupport
public import ANNS.ChapterIII.PshAtlasSigns
public import ANNS.ChapterIII.StrictTube

/-! # ANNS III.2.94. Germs, addition, positive dilations, and extension across the minus-infinity locus. -/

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

open Plurisubharmonic.Envelope

theorem PshOn.congr (hu : A.PshOn u U) (ho : IsOpen U) (he : EqOn u w U) :
    A.PshOn w U := fun _ hx ↦ (hu _ hx).congr (he.eventuallyEq_of_mem (ho.mem_nhds hx))

theorem psh_constant (A : Atlas X) (U : Set X) (b : WithBot ℝ) :
    A.PshOn (fun _ ↦ b) U := fun _ _ ↦ ⟨univ,isOpen_univ,trivial,constant _ _⟩

theorem PshOn.add (hu : A.PshOn u U) (hw : A.PshOn w U) : A.PshOn (u+w) U := by
  intro x hx
  obtain ⟨D,hd,hx',hp⟩ := hu x hx
  obtain ⟨S,hs,hy,hq⟩ := hw x hx
  exact ⟨D ∩ S,hd.inter hs,⟨hx',hy⟩,
    (hp.mono inter_subset_left).add (hq.mono inter_subset_right) (hd.inter hs)⟩

theorem PshOn.scale_pos (hu : A.PshOn u U) {c : ℝ} (hc : 0 < c) :
    A.PshOn (scale c ∘ u) U := by
  intro x hx
  obtain ⟨D,hd,hx',hp⟩ := hu x hx
  exact ⟨D,hd,hx',hp.scale_pos hc hd⟩

theorem psh_of_finite (ho : IsOpen U) (hu : UpperSemicontinuousOn u U)
    (h : ∀ x ∈ U, u x ≠ ⊥ → A.PshAt u x) : A.PshOn u U := by
  intro x hx
  let a := A.chart x
  refine ⟨coordsOn a U,open_coords _ ho,mem_coords (A.mem x) hx,?_⟩
  apply of_slice_support (open_coords a ho)
    (hu.comp (a.e.continuousOn_symm.mono inter_subset_left) (fun _ hz ↦ hz.2))
  intro z hz v _
  by_cases he : u (a.e.symm z) = ⊥
  · exact ⟨univ,isOpen_univ,trivial,_,bottom _,he.symm,fun _ _ ↦ bot_le⟩
  have hp := (psh_iff (A.admits_chart x) (a.e.map_target hz.1)).mp (h _ hz.2 he)
  unfold PshIn at hp
  rw [show (A.chart x).e ((A.chart x).e.symm z) = z from a.e.right_inv hz.1] at hp
  obtain ⟨D,hd,hz',hg⟩ := hp
  exact ⟨D,hd,hz',_,hg,rfl,fun _ _ ↦ le_rfl⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
