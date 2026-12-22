module

public import ANNS.ChapterIII.MarkedContactTrace

/-! # ANNS III.2.71–72. Simultaneous transforms of a marked ideal, contact equation and coefficient ideal -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

/-- Public data at an intermediate stage. C is the actual transform of
the original coefficient ideal; it need not equal the coefficient ideal
computed afresh from A. -/
def CoefficientTransform (A : FiniteIdeal R) (n : ℕ) (M C : FiniteIdeal R) : Prop :=
  ∃ (L : LocRingSpC) (g : IsComplexManifold L) (P H : FiniteIdeal L)
    (i : R ⟶ L) (k : ℕ) (r : Route i k),
    Contact g P n H ∧ r.Follow H 1 M ∧ r.Follow P (n+1) A ∧
      r.Follow (P.coefficient g n) (factorial (n+1)) C

namespace CoefficientTransform

theorem start (e : Contact h A n M) :
    CoefficientTransform A n M (A.coefficient h n) := by
  let i : R ⟶ R := 𝟙 R
  let _ : LocallyRingedSpace.IsOpenImmersion i.val := iso_open (Iso.refl R)
  exact ⟨R,h,A,M,i,0,.chart i,e,M.pull_id.symm,A.pull_id.symm,
    (A.coefficient h n).pull_id.symm⟩

variable (c : CoefficientTransform A n M C)
include c

theorem manifold : IsComplexManifold R := by
  obtain ⟨L,g,P,H,i,k,r,_⟩ := c
  exact r.manifold g

theorem contact : Contact c.manifold A n M := by
  obtain ⟨L,g,P,H,i,k,r,w,p,f,v⟩ := c
  exact Route.Follow.contact_at w p f

theorem equation : SimpleEquation M := c.contact.toSimpleEquation

theorem space : IsComplexManifold M.ideal.object := c.equation.manifold c.manifold

theorem subset : locus A.ideal (n+1) ⊆ M.ideal.support := by
  rw [Nat.add_comm n 1]
  exact c.contact.subset

theorem equivalent : Equivalent A (n+1) C (factorial (n+1)) := by
  obtain ⟨L,g,P,H,i,k,r,w,p,f,v⟩ := c
  exact Equivalent.tail (Equivalent.symm (P.coefficient_equiv g n)) f v

theorem tail (u : r.Follow M 1 N) (f : r.Follow A (n+1) D)
    (v : r.Follow C (factorial (n+1)) E) : CoefficientTransform D n N E := by
  obtain ⟨L,g,P,H,i,k,t,w,p,j,l⟩ := c
  exact ⟨L,g,P,H,_,_,t.comp r,w,p.comp u,j.comp f,l.comp v⟩

theorem restrict (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    CoefficientTransform (A.pull i) n (M.pull i) (C.pull i) :=
  c.tail (Route.chart_follow M 1 i) (Route.chart_follow A _ i) (Route.chart_follow C _ i)

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
