module

public import ANNS.ChapterIII.LocalBlowStabilizing

/-! # ANNS III.2.71–72. A single limit map and its agreement with all late stages on compact neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1210000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

namespace Stabilizing
variable {d : Stabilizing W}

/-- One global map is obtained, without any smoothness condition on
the complement of W and without new blowups on the overlaps. -/
theorem glue (d : Stabilizing W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Restricts π d.chart := by
  have q := (d.initial 0).modification
  obtain ⟨G,π,p,t⟩ := d.compatible.modification q.target q.targetReduced d.cover q.analytic
  refine ⟨G,π,⟨p,near_any p ?_⟩,t⟩
  intro K k
  obtain ⟨j,v⟩ := d.compatible.compact d.cover k
  exact t.near k v (d.factored j)

/-- All sufficiently late levels and the resulting global map have
a common full inverse image on one open neighborhood of a given compact
set. In particular the agreement is not merely pointwise. -/
theorem agrees (d : Stabilizing W) (a : Restricts π d.chart) (k : IsCompact K) :
    ∃ (c : Chart W), K ⊆ c.region ∧ Nonempty (Square c.incl c.proj π) ∧
      ∀ᶠ n in atTop, Nonempty (Square c.incl c.proj (d.map n)) := by
  obtain ⟨j,v⟩ := d.compatible.compact d.cover k
  exact ⟨d.chart j,v,a j,eventually_atTop.2 ⟨j,fun _ l => d.square_later l⟩⟩

/-- Detect the remaining singularities on the already stabilized opens. -/
theorem singular_limit (d : Stabilizing W) (a : Restricts π d.chart)
    (b : ∀ n, ∀ x ∈ singular (d.space n), (d.map n).val.base x ∈ d.region n →
      (d.map n).val.base x ∈ Z) :
    singular G ⊆ π.val.base ⁻¹' Z := by
  intro x hx
  obtain ⟨n,D,y,rfl⟩ := a.cover d.cover x
  have e : π.val.base (D.lift.val.base y) = (d.map n).val.base ((d.square n).lift.val.base y) :=
    (D.point _).trans ((d.square n).point _).symm
  have t := (SingularLocus.preimage_open D.lift).le
    (show y ∈ D.lift.val.base ⁻¹' singular G from hx)
  rw [mem_preimage,e]
  apply b n _ ((SingularLocus.preimage_open (d.square n).lift).ge t)
  rw [← d.chart_region,(d.square n).point]
  exact (d.chart n).inside y

end Stabilizing

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
