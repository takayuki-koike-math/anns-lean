module

public import ANNS.ChapterIII.NaturalTrial

/-! # ANNS III.2.71–72. An obstruction specific to a globally natural-number-indexed resolution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

/-- Arbitrarily long tests, allowed to depend on the finite prefix support. -/
def Unbounded (R : LocRingSpC) : Prop :=
  ∀ ⦃A⦄, Thin R A → ∀ n, ∃ (S : LocRingSpC) (f : S ⟶ R), Trial A n f

theorem Unbounded.obstruction (t : Unbounded R) (h : IsComplexSpace R)
    (u : Reduced R) : ¬ Reached R := by
  rintro ⟨A,a,T,π,n,s,W,w,i,c⟩
  obtain ⟨S,f,b⟩ := t a n
  obtain ⟨L,v,q,B,C,d⟩ := b.lifts s
  exact d.excludes (s.over a.analytic (a.dense h u)) w i c

theorem Unbounded.no_tower (t : Unbounded R) (k : Detects R K) (g : IsComplexManifold T) :
    ¬ Nonempty (Tower π (singular R)) := by
  rintro ⟨b⟩
  exact t.obstruction b.start.target b.start.targetReduced (k.reached g b)

theorem Unbounded.no_input (t : Unbounded R) (k : Detects R K) (h : IsComplexSpace R)
    (u : Reduced R) : ¬ DesingularizationInput :=
  fun b => t.obstruction h u (necessary b h u k)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
