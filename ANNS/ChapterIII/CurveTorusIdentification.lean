module

public import ANNS.ChapterIII.CurveLatticeCharts

/-! # ANNS III.2.178. Descent of the covering isomorphism to the elliptic curve model -/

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
variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

theorem period_iso (e : Curve L ≃ₜ X) (he : ∀ z,e (project L z) = p z)
    (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line) :
    ∃ E : (Elliptic.model L).Biholo A,∀ z,E.e (project L z) = p z := by
  refine ⟨⟨e.toEquiv,?_,?_⟩,he⟩
  · intro x
    apply ((ha.1 _).comp (representative_regular L x)).congr
    filter_upwards [project_representative L x] with y hy
    exact (he _).symm.trans (congrArg e hy)
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk_surjective (s:=L.toAddSubgroup)) y
    change A.RegularAt _ _ (e (project L z))
    rw [he z]
    apply ((project_regular L _).comp (ha.2 z)).congr
    let h := hp.isLocalHomeomorph
    filter_upwards [(h.localInverseAt z).open_source.mem_nhds
      h.apply_self_mem_localInverseAt_source] with a ha'
    exact e.injective ((he _).trans ((h.apply_localInverseAt_of_mem ha').trans
      (e.apply_symm_apply a).symm))

def IsElliptic (A : Atlas X) : Prop :=
  ∃ (Λ : Submodule ℤ ℂ) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
    Nonempty ((Elliptic.model Λ).Biholo A)

theorem isElliptic_of_plane [ConnectedSpace X] [CompactSpace X]
    (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line) :
    IsElliptic A := by
  let h := periodic_of_plane hp ha
  let _ : DiscreteTopology h.lattice := h.discrete
  obtain ⟨e,he⟩ := h.quotient_homeo
  obtain ⟨E,_⟩ := period_iso h.lattice e he hp ha
  exact ⟨h.lattice,inferInstance,h.isLattice,⟨E⟩⟩

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
