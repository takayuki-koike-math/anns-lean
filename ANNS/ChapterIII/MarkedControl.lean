module

public import ANNS.ChapterIII.MarkedSupport

/-! # ANNS III.2.71–72. Controlled transforms for smooth centres on reduced complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

variable (a : LocallyFinitelyGenerated I.asModule) (b : Stage π Z)

def AlongCenter (I : DefiningIdeal R) (Z : Set R.space) (n : ℕ) :=
  Divisible I (vanishing R Z) n

def exceptional (π : T ⟶ R) (Z : Set R.space) := extendIdeal π (vanishing R Z)

def control (π : T ⟶ R) (Z : Set R.space) (I : DefiningIdeal R) (n : ℕ) : DefiningIdeal T :=
  remove (extendIdeal π I) (exceptional π Z) n

theorem AlongCenter.restrict (e : AlongCenter I Z n) (i : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    AlongCenter (extendIdeal i I) (i.val.base ⁻¹' Z) n := by
  rw [AlongCenter,← IdentityGluing.vanishing_pull]
  exact Divisible.pull e i

theorem AlongCenter.support (e : AlongCenter I Z n) (h : AnalyticSubset R Z) (hn : 0 < n) :
    Z ⊆ I.support := by
  have hs := Divisible.support e hn
  rwa [support_vanishing h] at hs

include b

theorem exceptional_invertible : Modules.Invertible (exceptional π Z).asModule :=
  (RegularCenter.universal b).invertible

theorem exceptional_support : (exceptional π Z).support = π.val.base ⁻¹' Z := by
  rw [exceptional,extend_support,support_vanishing b.smooth.1]

theorem exceptional_reduced (h : IsComplexManifold R) :
    exceptional π Z = vanishing T (π.val.base ⁻¹' Z) := total_ideal h b

include a

theorem AlongCenter.finite (e : AlongCenter I Z n) :
    LocallyFinitelyGenerated (control π Z I n).asModule :=
  (Divisible.pull e π).finite (extend_finite π a) (exceptional_invertible b)

theorem AlongCenter.coherent (e : AlongCenter I Z n) :
    (control π Z I n).IsCoherent :=
  b.over.source.coherent.sub (control π Z I n).sub.ι (e.finite a b)

theorem AlongCenter.factors (e : AlongCenter I Z n) :
    Factors (extendIdeal π I) (exceptional π Z) n (control π Z I n) :=
  (Divisible.pull e π).factors (extend_finite π a) (exceptional_invertible b)

theorem AlongCenter.stalk (e : AlongCenter I Z n) (h : IsComplexManifold R) (y : T.space) :
    Ideal.map (Pullback.sharp π y) (I.atPoint (π.val.base y)) =
    (vanishing T (π.val.base ⁻¹' Z)).atPoint y ^ n * (control π Z I n).atPoint y := by
  rw [← extended_stalk,← exceptional_reduced b h]
  exact e.factors a b y

theorem AlongCenter.zero_set (e : AlongCenter I Z n) (hn : 0 < n) :
    π.val.base ⁻¹' I.support = (π.val.base ⁻¹' Z) ∪ (control π Z I n).support := by
  rw [← extend_support,(e.factors a b).support hn,exceptional_support b]

theorem AlongCenter.off (e : AlongCenter I Z n) (he : π.val.base y ∉ Z) :
    (control π Z I n).atPoint y = (extendIdeal π I).atPoint y :=
  ((e.factors a b).off (by rw [exceptional_support b]; exact he)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
