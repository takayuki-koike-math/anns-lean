module

public import ANNS.ChapterIII.MarkedLowerCompanion

/-! # ANNS III.2.71–72. Reading the total ideal and formula (168) at the end of a sequence of mark one -/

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
open Monomial Threshold
variable [Fintype ι] {ℱ : ι → Set R.space} {v : Boundary ℱ} {u : ι → ℕ}
    [Fintype σ] {ℰ : σ → Set T.space} {w : Boundary ℰ}

theorem FiniteIdeal.one_iff (A : FiniteIdeal R) :
    locus A.ideal 1 = ∅ ↔ A=1 := by
  rw [locus_one,eq_empty_iff_forall_notMem]
  constructor
  · intro u
    apply FiniteIdeal.ext
    intro x
    rw [FiniteIdeal.one_at,Ideal.one_eq_top]
    exact not_ne_iff.mp (fun h => u x (A.ideal.mem_support.mpr h))
  rintro rfl x hx
  apply (1 : FiniteIdeal R).ideal.mem_support.mp hx
  exact (FiniteIdeal.one_at x).trans Ideal.one_eq_top

theorem Route.Follow.cleared_one (f : r.Follow A 1 D) (g : IsComplexManifold R) :
    locus D.ideal 1 = ∅ ↔ A.pull π = r.exceptionalProduct g := by
  rw [FiniteIdeal.one_iff,f.total g,pow_one]
  exact ⟨fun e => by rw [e,mul_one],fun e => FiniteIdeal.cancel (r.exceptional_line g)
    (e.trans (mul_one _).symm)⟩

theorem Route.Ends.total_one (f : r.Ends A 1 ∅) (g : IsComplexManifold R) :
    A.pull π = r.exceptionalProduct g := by
  obtain ⟨D,v,e⟩ := f
  exact (v.cleared_one g).mp e

theorem Route.Ends.log (f : r.Ends A 1 ∅) (g : IsComplexManifold R)
    (p : r.Unrestricted) (a : Dense A.ideal.supportᶜ)
    (v : Simple T (r.exceptionalProduct g).ideal.support) :
    LogResolution A.ideal π := by
  have w := f.total_one g
  rw [← w] at v
  change Simple T (extendIdeal π A.ideal).support at v
  rw [extend_support] at v
  obtain ⟨D,t,_⟩ := f
  have s := t.steps g p
  have m := t.modification g p (by decide) a
  rw [locus_one] at s m
  refine ⟨r.manifold g,⟨_,s⟩,m,?_,v⟩
  change Modules.Invertible (A.pull π).ideal.asModule
  rw [w]
  exact r.exceptional_line g

theorem Route.Ends.monomial_log (f : r.Ends A 1 ∅) (g : IsComplexManifold R)
    (p : r.Unrestricted) (a : Dense A.ideal.supportᶜ)
    {e : σ → ℕ} (t : r.exceptionalProduct g = Threshold.single w e) :
    LogResolution A.ideal π := by
  apply f.log g p a
  rw [t]
  exact Threshold.simple w e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
