module

public import ANNS.ChapterIII.PshAtlasIntegrability
public import ANNS.ChapterIII.LogAtlasPotentials
public import ANNS.ChapterIII.AtlasEnvelope

/-! # ANNS III.2.93. Connected coordinate neighborhoods and the three notions of pluripolarity. -/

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

theorem connected_nhds (A : Atlas X) (h : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨s,hs,hd⟩ := Metric.isOpen_iff.mp (open_coords (A.chart x) ho) _
    (mem_coords (A.mem x) hx)
  obtain ⟨hy,hv,hc,ht,_⟩ := connected_window (A.mem x) isOpen_ball
    (convex_ball _ _) hd (mem_ball_self hs)
  exact ⟨_,hv,hc,hy,ht.trans hw⟩

def Pluripolar (A : Atlas X) (E : Set X) : Prop :=
  ∀ x : X, ∃ (U : Set X) (φ : X → WithBot ℝ), IsOpen U ∧ IsConnected U ∧ x ∈ U ∧
    A.PshOn φ U ∧ (∃ y ∈ U, φ y ≠ ⊥) ∧ ∀ y ∈ U, y ∈ E → φ y = ⊥

def LocallyCompletePluripolar (A : Atlas X) (E : Set X) : Prop :=
  ∀ x : X, ∃ (U : Set X) (φ : X → WithBot ℝ), IsOpen U ∧ IsConnected U ∧ x ∈ U ∧
    A.PshOn φ U ∧ (∃ y ∈ U, φ y ≠ ⊥) ∧ ∀ y ∈ U, y ∈ E ↔ φ y = ⊥

def CompletePluripolar (A : Atlas X) (E : Set X) : Prop :=
  ∃ φ : X → WithBot ℝ, A.PshOn φ univ ∧ NontrivialComponents univ φ ∧
    E = {x | φ x = ⊥}

theorem Pluripolar.mono (h : A.Pluripolar E) (hL : L ⊆ E) : A.Pluripolar L := by
  intro x
  obtain ⟨W,p,ho,hc,hx,hp,hn,he⟩ := h x
  exact ⟨W,p,ho,hc,hx,hp,hn,fun y hy h' ↦ he y hy (hL h')⟩

theorem LocallyCompletePluripolar.pluripolar (h : A.LocallyCompletePluripolar E) :
    A.Pluripolar E := by
  intro x
  obtain ⟨W,p,ho,hc,hx,hp,hn,he⟩ := h x
  exact ⟨W,p,ho,hc,hx,hp,hn,fun y hy ↦ (he y hy).mp⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
