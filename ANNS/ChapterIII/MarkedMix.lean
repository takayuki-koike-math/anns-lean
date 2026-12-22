module

public import ANNS.ChapterIII.MarkedWeights

/-! # ANNS III.2.71–72. Two different marks commute with controlled transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open ANNS.ChapterIII.VanishingOrder SurfaceDescent
variable {A B : FiniteIdeal R} {K : Set R.space}

theorem AlongCenter.mix (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z m) :
    AlongCenter (A.mix n B m).ideal Z (n*m) := by
  have e : AlongCenter (B ^ n).ideal Z (n*m) := Nat.mul_comm m n ▸ b.pow n
  exact (a.pow m).sup e

theorem along_mix (h : IsComplexManifold R) (hz : Smooth R Z) (hn : 0 < n) (hm : 0 < m) :
    AlongCenter (A.mix n B m).ideal Z (n*m) ↔
      AlongCenter A.ideal Z n ∧ AlongCenter B.ideal Z m := by
  rw [centre_iff h (A.mix n B m).finite hz,FiniteIdeal.locus_mix h hn hm,
    centre_iff h A.finite hz,centre_iff h B.finite hz,subset_inter_iff]

theorem FiniteIdeal.up_mix (g : Stage π Z)
    (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z m) :
    (A.mix n B m).up g (a.mix b) = (A.up g a).mix n (B.up g b) m := by
  apply up_eq
  intro y
  rw [pull_mix,mix,mix,sup_at,sup_at,pow_at,pow_at,pow_at,pow_at,
    total g a,total g b,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm m n,Ideal.mul_sup]

theorem FiniteIdeal.locus_up_mix (h : IsComplexManifold T) (g : Stage π Z)
    (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z m) (hn : 0 < n) (hm : 0 < m) :
    locus ((A.mix n B m).up g (a.mix b)).ideal (n*m) =
      locus (A.up g a).ideal n ∩ locus (B.up g b).ideal m := by
  rw [up_mix,locus_mix h hn hm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
