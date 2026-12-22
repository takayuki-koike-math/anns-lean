module

public import ANNS.ChapterIII.MarkedTransverseUp

/-! # ANNS III.2.71–72. Transverse derivations of successive ideals along a hypersurface -/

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

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
variable {A B M : FiniteIdeal R} (h : IsComplexManifold R) (b : Stage π Z)

def TransverseAlong (M A B : FiniteIdeal R) : Prop :=
  ∀ x ∈ M.ideal.support,
    Transverse (constants R x) (M.atPoint x) (A.atPoint x) (B.atPoint x)

theorem transverse_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (y : T.space) :
    Transverse (constants T y) ((M.pull i).atPoint y) ((A.pull i).atPoint y) ((B.pull i).atPoint y)
      ↔ Transverse (constants R (i.val.base y)) (M.atPoint (i.val.base y))
        (A.atPoint (i.val.base y)) (B.atPoint (i.val.base y)) := by
  rw [FiniteIdeal.pull_at,FiniteIdeal.pull_at,FiniteIdeal.pull_at]
  exact Transverse.iff_map (openStalk i y) (compatible i y)

theorem TransverseAlong.pull (e : TransverseAlong M A B) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    TransverseAlong (M.pull i) (A.pull i) (B.pull i) := by
  intro y hy
  apply (transverse_open i y).mpr
  apply e
  exact (extend_support i M.ideal).le hy

theorem SimpleEquation.transverse (w : SimpleEquation M) (A : FiniteIdeal R) :
    TransverseAlong M A (A.derived h 1) := by
  intro x hx
  obtain ⟨z,_,e⟩ := (line_iff.mpr w.invertible).generator x
  have t : z ∈ M.atPoint x := e.ge (Ideal.mem_span_singleton_self _)
  have v : z ∉ maximalIdeal (LocalRing R x) ^ 2 := by
    intro g
    apply w.order x
    change M.ideal.atPoint x ≤ _ ^ 2
    rw [e,Ideal.span_singleton_le_iff_mem]
    exact g
  obtain ⟨_,⟨u⟩⟩ := maximal_frame h x
  rw [FiniteIdeal.derived_at]
  exact Transverse.initial u (le_maximalIdeal (M.ideal.mem_support.mp hx) t) v e _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
