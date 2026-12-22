module

public import ANNS.ChapterIII.MarkedUnitIdeal

/-! # ANNS III.2.71–72. The product of all exceptional ideals pulled to the last space -/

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

namespace Route

def exceptionalProduct : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → IsComplexManifold R → FiniteIdeal T
  | _,_,_,_,@Route.chart _ _ _ _,_ => 1
  | _,_,π,_,@Route.blow _ _ _ Z b,h =>
    ⟨exceptional π Z,(coherent_of_invertible (example_2_31_i (RegularCenter.manifold h b))
      (exceptional_invertible b)).1⟩
  | _,_,_,_,@Route.comp _ _ _ _ ρ _ _ r s,h =>
    (exceptionalProduct r h).pull ρ * exceptionalProduct s (r.manifold h)

theorem exceptional_chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    (chart i).exceptionalProduct h = 1 := rfl

theorem exceptional_blow (b : Stage π Z) :
    ((blow b).exceptionalProduct h).ideal = exceptional π Z := rfl

theorem exceptional_comp (r : Route π k) (s : Route ρ d) :
    (r.comp s).exceptionalProduct h =
      (r.exceptionalProduct h).pull ρ * s.exceptionalProduct (r.manifold h) := rfl

theorem Follow.invertible (f : r.Follow A n D) (h : IsComplexManifold R)
    (a : Modules.Invertible A.ideal.asModule) : Modules.Invertible D.ideal.asModule := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact invertible_pull i a
  | blow b =>
    obtain ⟨v,rfl⟩ := f
    exact v.invertible h b a
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    exact il v (r.manifold h) (ih u h a)

theorem exceptional_line (r : Route π k) (h : IsComplexManifold R) :
    Modules.Invertible (r.exceptionalProduct h).ideal.asModule := by
  induction r with
  | chart i => exact FiniteIdeal.one_invertible _
  | blow b => exact exceptional_invertible b
  | comp r s ih il =>
    rw [exceptional_comp]
    exact FiniteIdeal.mul_invertible ((s.zero _).invertible (r.manifold h) (ih h))
      (il (r.manifold h))

theorem Follow.total (f : r.Follow A n D) (h : IsComplexManifold R) :
    A.pull π = r.exceptionalProduct h ^ n * D := by
  induction r with
  | chart i => rw [exceptional_chart,one_pow,one_mul]; exact Eq.symm f
  | blow b =>
    obtain ⟨a,rfl⟩ := f
    apply FiniteIdeal.ext
    intro y
    rw [FiniteIdeal.mul_at,FiniteIdeal.pow_at]
    exact FiniteIdeal.total b a y
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    rw [FiniteIdeal.pull_comp,ih u h,FiniteIdeal.pull_mul,FiniteIdeal.pull_pow,
      il v (r.manifold h),exceptional_comp,mul_pow,mul_assoc]

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
