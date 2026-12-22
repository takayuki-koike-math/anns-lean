module

public import ANNS.ChapterIII.PlaneCoverBasis
public import ANNS.ChapterIII.PlaneCoverRescale
public import ANNS.ChapterIII.CurveTorusIdentification

/-! # ANNS III.2, p. 515. Normalized elliptic quotients with the marked point and projection. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

/-- A marking of a complex torus by the standard generators of its period group. -/
def Normalized (L : Submodule ℤ ℂ) (τ : ℂ) : Prop :=
  0 < τ.im ∧ ∀ z : ℂ,z ∈ L ↔ ∃ i j : ℤ,z = (i:ℂ) + (j:ℂ)*τ

theorem rank_two [ConnectedSpace X] (hp : IsCoveringMap p)
    (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line)
    (hl : Submodule.span ℝ ((periodic_of_plane hp ha).periods : Set ℂ) = ⊤) :
    ∃ (u τ : ℂ) (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (E : (Elliptic.model L).Biholo A),u ≠ 0 ∧ Normalized L τ ∧
        E.e (project L 0) = p 0 ∧ ∀ z,E.e (project L z) = p (u*z) := by
  let h := periodic_of_plane hp ha
  let _ := compact_of_periods h hl
  let _ : DiscreteTopology h.lattice := h.discrete
  let _ := h.isLattice
  obtain ⟨u,τ,hu,hτ,hl'⟩ := periods_basis h.lattice
  obtain ⟨hq,hb⟩ := rescale hp ha hu
  let k := periodic_of_plane hq hb
  let _ : DiscreteTopology k.lattice := k.discrete
  obtain ⟨e,he⟩ := k.quotient_homeo
  obtain ⟨E,hE⟩ := period_iso k.lattice e he hq hb
  refine ⟨u,τ,k.lattice,inferInstance,k.isLattice,E,hu,⟨hτ,fun z => ?_⟩,
    (hE 0).trans (congrArg p (mul_zero u)),hE⟩
  change p (u*z) = p (u*0) ↔ _
  rw [mul_zero]
  change u*z ∈ h.lattice ↔ _
  rw [hl']
  simp_rw [mul_right_inj' hu]

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
