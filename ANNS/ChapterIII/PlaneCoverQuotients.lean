module

public import ANNS.ChapterIII.PlaneCoverCylinder
public import ANNS.ChapterIII.PlaneCoverElliptic

/-! # ANNS III.2, p. 515. The three plane quotients and the disk alternative. -/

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

/-- The lattice basis is part of this conclusion. In particular it can be used to
write a suspension in the coordinate with periods 1 and τ. -/
def MarkedElliptic (A : Atlas X) : Prop :=
  ∃ (τ : ℂ) (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    Normalized L τ ∧ Nonempty ((Elliptic.model L).Biholo A)

variable [ConnectedSpace X]

theorem plane_quotient (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo punctured) ∨ MarkedElliptic A := by
  let h := periodic_of_plane hp ha
  let _ : DiscreteTopology h.periods := h.discrete
  by_cases hL : Submodule.span ℝ (h.periods : Set ℂ) = ⊤
  · obtain ⟨_,τ,L,hd,hz,E,_,hn,_⟩ := rank_two hp ha hL
    exact .inr (.inr ⟨τ,L,hd,hz,hn,⟨E⟩⟩)
  by_cases h0 : ∀ w,p w = p 0 → w = 0
  · obtain ⟨E,_⟩ := zero hp ha h0
    exact .inl ⟨E⟩
  push Not at h0
  obtain ⟨w,hw,hne⟩ := h0
  obtain ⟨u,hu,he⟩ := cyclic h.periods (w := w) hw hne hL
  obtain ⟨E,_⟩ := rank_one hp ha hu he
  exact .inr (.inl ⟨E⟩)

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
