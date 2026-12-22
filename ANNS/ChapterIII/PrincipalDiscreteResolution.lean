module

public import ANNS.ChapterIII.PrincipalDiscreteNeighborhood

/-! # ANNS III.2.71–72. Log resolutions near compact sets with isolated centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

variable {K : Set R.space}

theorem ReductionsOn.restrict_to (a : ReductionsOn I (K ∩ I.support))
    (U : Opens R.space) (e : (U : Set R.space) ∩ I.support = K ∩ I.support) :
    ReductionsOn (Resolution.restrict I U) (Resolution.restrict I U).support := by
  intro y hy
  obtain ⟨m,hm⟩ := a _ (e.le ((restrict_bij U I).mapsTo hy))
  exact ⟨m,ReducesPower.open_pull (i := inclusion R U) (x := y) (I := I) hm⟩

theorem resolve_along (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (a : ReductionsOn I (K ∩ I.support)) :
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ I.support = K ∩ I.support ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
        Steps π (Resolution.restrict I U).support (K ∩ I.support).ncard ∧
          LogResolution (Resolution.restrict I U) π := by
  have hw := analytic_closed (analytic_support I hi.1)
  have hf := finite_along hw hc d
  obtain ⟨U,hu,e⟩ := exact_neighborhood hw d
  have b := restrict_bij U I
  rw [e] at b
  obtain ⟨T,π,t,z⟩ := resolve_finite (example_2_3_open h U) (restrict_coherent h hi U)
    (restrict_nonzero h hi hn U)
    ((hf.preimage (embedding (inclusion R U)).injective.injOn).subset b.mapsTo) (a.restrict_to U e)
  rw [b.ncard_eq] at t
  exact ⟨U,hu,e,T,π,t,z⟩

theorem construction_along (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (a : ReductionsOn I (K ∩ I.support)) :
    ∃ U : Opens R.space, K ⊆ U ∧ LocalConstruction I U := by
  obtain ⟨U,hu,_,T,π,t,z⟩ := resolve_along h hi hn hc d a
  exact ⟨U,hu,T,π,_,z.smooth,t,z.principal.invertible,z.principal.normal⟩

theorem discrete_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (d : _root_.IsDiscrete I.support)
    (a : ReductionsOn I I.support) (K : Set R.space) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil b.smooth D) := by
  obtain ⟨U,hu,_,T,π,_,b⟩ := resolve_along h hi hn hc (isolated_along d K)
    (fun x hx => a x hx.2)
  exact ⟨U,hu,T,π,b,b.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
