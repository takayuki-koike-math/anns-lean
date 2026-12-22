module

public import ANNS.ChapterIII.MarkedJets

/-! # ANNS III.2.71–72. The order locus is analytic and tests divisibility along every smooth centre -/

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

def derivativeIdeal (I : DefiningIdeal R) (k : ℕ) : DefiningIdeal R :=
  conditions (jets I.atPoint k)

def locus (I : DefiningIdeal R) (k : ℕ) : Set R.space :=
  {x | I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ k}

theorem locus_zero (I : DefiningIdeal R) : locus I 0 = Set.univ :=
  eq_univ_of_forall fun x => by
    change I.atPoint x ≤ _ ^ 0
    rw [pow_zero,Ideal.one_eq_top]
    exact le_top

theorem locus_one (I : DefiningIdeal R) : locus I 1 = I.support := by
  ext x
  change I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ 1 ↔ _
  rw [pow_one,DefiningIdeal.mem_support]
  exact ⟨fun h e => (maximalIdeal.isMaximal _).ne_top (top_unique (e.ge.trans h)),
    le_maximalIdeal⟩

theorem locus_anti (I : DefiningIdeal R) (h : m ≤ n) : locus I n ⊆ locus I m :=
  fun x hx => (show I.atPoint x ≤ _ from hx).trans (Ideal.pow_le_pow_right h)

theorem AlongCenter.locus_subset (e : AlongCenter I Z n) (h : AnalyticSubset R Z) :
    Z ⊆ locus I n := by
  intro p hp
  have ht := (vanishing R Z).mem_support.mp ((support_vanishing h).ge hp)
  exact (e p).trans (Ideal.pow_right_mono (le_maximalIdeal ht) n)

variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

include h a

theorem derivative_finite (k : ℕ) : LocallyFinitelyGenerated (derivativeIdeal I k).asModule :=
  ((local_iff.mpr a).jets h k).finite

theorem derivative_coherent (k : ℕ) : (derivativeIdeal I k).IsCoherent :=
  ((local_iff.mpr a).jets h k).coherent (example_2_31_i h)

theorem derivative_stalk (k : ℕ) (x : R.space) :
    (derivativeIdeal I k).atPoint x = jet (constants R x) (I.atPoint x) k :=
  ((local_iff.mpr a).jets h k).stalk x

theorem locus_eq (k : ℕ) : locus I (k+1) = (derivativeIdeal I k).support := by
  rw [← locus_one]
  ext x
  change I.atPoint x ≤ _ ^ (k+1) ↔ (derivativeIdeal I k).atPoint x ≤ _ ^ 1
  rw [pow_one,derivative_stalk h a,point_test h x]

theorem analytic_locus (k : ℕ) : AnalyticSubset R (locus I k) := by
  cases k with
  | zero => rw [locus_zero]; exact all_analytic _
  | succ k => rw [locus_eq h a]; exact analytic_support _ (derivative_finite h a _)

theorem centre_iff (hz : Smooth R Z) : AlongCenter I Z n ↔ Z ⊆ locus I n := by
  refine ⟨fun e => e.locus_subset hz.1,?_⟩
  intro g x
  by_cases hx : x ∈ Z
  · cases n with
    | zero => simp [Ideal.one_eq_top]
    | succ n =>
      rw [← normal_test h hz hx,← derivative_stalk h a]
      exact (supported _ x).trans (vanishing_le (Eventually.of_forall fun y hy =>
        (locus_eq h a n).le (g hy)))
  rw [(vanishing R Z).off_support (by rw [support_vanishing hz.1]; exact hx),
    ← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  exact le_top

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
