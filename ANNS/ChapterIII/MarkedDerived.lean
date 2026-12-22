module

public import ANNS.ChapterIII.MarkedInclusion

/-! # ANNS III.2.71–72. Lowering a mark by taking derivatives along an admissible sequence -/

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

variable {A B C H₁ : FiniteIdeal R} {F₁ : FiniteIdeal T}
variable (h : IsComplexManifold R) (b : Stage π Z)

namespace FiniteIdeal

def derived (A : FiniteIdeal R) (h : IsComplexManifold R) (d : ℕ) : FiniteIdeal R :=
  ⟨derivativeIdeal A.ideal d,derivative_finite h A.finite d⟩

theorem derived_at (A : FiniteIdeal R) (d : ℕ) (x : R.space) :
    (A.derived h d).atPoint x = jet (constants R x) (A.atPoint x) d :=
  derivative_stalk h A.finite d x

theorem derived_zero (A : FiniteIdeal R) : A.derived h 0 = A := by
  apply ext
  intro x
  rw [derived_at,jet]

theorem derived_add (A : FiniteIdeal R) (n d : ℕ) :
    A.derived h (n+d) = (A.derived h n).derived h d := by
  apply ext
  intro x
  rw [derived_at,derived_at,derived_at,jet_add]

theorem derived_le (e : A ≤ B) (d : ℕ) : A.derived h d ≤ B.derived h d := by
  intro x
  rw [derived_at,derived_at]
  induction d with
  | zero => exact e x
  | succ d ih => exact diff_mono _ ih

theorem derived_mono (A : FiniteIdeal R) : Monotone (A.derived h) := by
  intro i j e x
  rw [derived_at,derived_at]
  exact jet_mono _ _ e

theorem derived_open (A : FiniteIdeal R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (d : ℕ) :
    (A.derived h d).pull i = (A.pull i).derived (OpenRestriction.manifold i h) d := by
  apply ext
  intro y
  exact congrArg (fun J : DefiningIdeal T => J.atPoint y) (derivative_open h A.finite i d).symm

theorem derived_locus (A : FiniteIdeal R) (hn : 0 < n) (d : ℕ) :
    locus (A.derived h d).ideal n = locus A.ideal (n+d) := by
  cases n with
  | zero => exact False.elim (lt_irrefl 0 hn)
  | succ n => exact derivative_locus h A.finite n d

theorem derived_along (a : AlongCenter A.ideal Z (n+d)) :
    AlongCenter (A.derived h d).ideal Z n := a.lower h A.finite

theorem derived_up (a : AlongCenter A.ideal Z (n+d)) :
    (A.derived h d).up b (derived_along h a) ≤
      (A.up b a).derived (RegularCenter.manifold h b) d :=
  a.giraud h A.finite b

theorem inherited (a : AlongCenter A.ideal Z (n+d)) (e : B ≤ A.derived h d) :
    B.up b (along e (derived_along h a)) ≤
      (A.up b a).derived (RegularCenter.manifold h b) d :=
  (up_le b e _ _).trans (derived_up h b a)

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
