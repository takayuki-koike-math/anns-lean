module

public import ANNS.ChapterIII.PlaneCurvePositive

/-! # ANNS Exercise III.3. The divisor class restricts trivially away from an effective divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

open Cartier Cartier.Twist Cartier.Pullback
variable {S T : LocRingSpC}

theorem away_value (h : IsComplexManifold S) (D : Weil.Divisor S) (hd : Weil.Effective D)
    {x : S.space} (hx : x ∉ Weil.support D) : Cartier.value S x (ofWeil h D) = 1 := by
  obtain ⟨p,e⟩ := zero_ofWeil h D hd
  have hu : IsUnit ((zeroFamily p).germ x) := by
    rw [← e,Principal.support] at hx
    exact not_not.mp hx
  rw [← (effective_at p x).choose_spec]
  obtain ⟨u,hu⟩ := hu
  exact Cartier.trivial_iff.mpr ⟨u,Units.ext (congrArg (embed _) hu)⟩

theorem restrict_away (h : IsComplexManifold S) (k : IsComplexManifold T)
    (φ : T ⟶ S) (D : Weil.Divisor S) (hd : Weil.Effective D)
    (ha : ∀ x,φ.val.base x ∉ Weil.support D) :
    restrictLine φ (lineOf h D) = 0 := by
  have hp : IsPull φ (ofWeil h D) 1 := by
    intro y
    rw [away_value h D hd (ha y),map_one]
    exact Carries.one _
  rw [restrict_weil h k D hp,toWeil_one,map_zero]

theorem restrict_disjoint (P Q : Component R) (h : Disjoint P.val Q.val) :
    restrictLine (branch P).map (lineOf manifold (single Q)) = 0 := by
  apply restrict_away _ (branch P).atlas.manifold _ _ (single_reduced Q).effective
  intro x
  rw [Modification.single_support]
  exact Set.disjoint_left.mp h (Adjunction.param_mem (X:=ambient) (A:=standard 2)
    (pureStd 2) res P (compactPrime P) x)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
