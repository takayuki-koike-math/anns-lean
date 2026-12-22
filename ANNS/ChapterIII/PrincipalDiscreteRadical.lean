module

public import ANNS.ChapterIII.PrincipalDiscreteResolution
public import ANNS.ChapterIII.SheafNullstellensatz

/-! # ANNS III.2.71–72. The reduced isolated case via the sheaf Nullstellensatz -/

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

theorem radical_eq_maximal (h : IsComplexSpace R) (hi : I.IsCoherent)
    (d : IsolatedAlong I.support K) (hx : x ∈ K ∩ I.support) :
    (I.atPoint x).radical = maximalIdeal (LocalRing R x) := by
  obtain ⟨V,hv,he⟩ := d x hx
  have e : I.support =ᶠ[𝓝 x] ({x} : Set R.space) := by
    filter_upwards [hv.eventually_mem (he.ge (mem_singleton x)).1] with y hy
    exact ⟨fun hz => he.le ⟨hy,hz⟩,fun hz => (he.ge hz).2⟩
  rw [← radical_stalk,← theorem_2_37_sheaf h I hi,vanishing_congr e,point_stalk]

theorem reductions_of_radical (h : IsComplexSpace R) (hi : I.IsCoherent)
    (d : IsolatedAlong I.support K)
    (hr : ∀ x ∈ K ∩ I.support, (I.atPoint x).IsRadical) :
    ReductionsOn I (K ∩ I.support) := by
  intro x hx
  refine ⟨1,reduces_of_eq ?_⟩
  rw [pow_one,← radical_eq_maximal h hi d hx]
  exact (hr x hx).radical.symm

theorem isolated_reduced_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (hr : ∀ x ∈ K ∩ I.support, (I.atPoint x).IsRadical) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        Steps π (Resolution.restrict I U).support (K ∩ I.support).ncard ∧
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil b.smooth D) := by
  obtain ⟨U,hu,_,T,π,t,b⟩ := resolve_along h hi hn hc d
    (reductions_of_radical (example_2_31_i h) hi d hr)
  exact ⟨U,hu,T,π,b,t,b.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
