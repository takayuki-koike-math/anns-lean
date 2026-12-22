module

public import ANNS.ChapterIII.MarkedCurveBound

/-! # ANNS III.2.71–72. Unconditional dimension descent for a marked ideal with contact in dimension at most two -/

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
open Components
variable {W K : Set R.space}
open Dimension

theorem SimpleEquation.dim_le (g : IsComplexManifold R) (w : SimpleEquation M)
    (hd : ∀ x, localDim R x ≤ ↑(d+1)) (y : M.ideal.object.space) :
    localDim M.ideal.object y ≤ ↑d := by
  obtain ⟨k,hk⟩ := (w.divisor_at g y.property).1
  have v := hd y.val
  rw [Dimension.smooth hk.1] at v
  have u : k+1 ≤ d+1 := by exact_mod_cast v
  rw [Dimension.smooth (w.dim g y hk.1)]
  exact_mod_cast Nat.le_of_succ_le_succ u

theorem CoefficientTransform.curve (c : CoefficientTransform A n M C)
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K) :
    ∃ k, Clears A (n+1) K (k+1) := by
  have d : ∀ y, localDim M.ideal.object y ≤ 1 := by
    simpa using c.equation.dim_le c.manifold (d := 1) (by simpa using hd)
  have v := M.ideal.presentation.closed.isProperMap.isCompact_preimage hc
  obtain ⟨k,u⟩ := curve_bound c.space d v (C.pull M.ideal.inclusionMap) (factorial_pos (n+1))
  exact ⟨k,c.clear_more u⟩

theorem Contact.low_dimension (w : Contact h A n M)
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K) :
    ∃ k, Clears A (n+1) K (k+1) :=
  (CoefficientTransform.start w).curve hd hc

theorem local_surface (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (o : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (y : T.space), i.val.base y = x ∧
      ∀ K : Set T.space, IsCompact K → ∃ k, Clears (A.pull i) (n+1) K (k+1) := by
  have o' : SurfaceDescent.HasOrder (A.atPoint x) (1+n) := Nat.add_comm n 1 ▸ o
  obtain ⟨T,i,hi,N,y,hy,w,_⟩ := local_contact g (A := A) (x := x) (n := n) o'
  refine ⟨T,i,hi,y,hy,fun _ => w.low_dimension ?_⟩
  intro z
  obtain ⟨d,u⟩ := (OpenRestriction.manifold i g).chart z
  rw [Dimension.smooth u,← Dimension.smooth ((ModeledAt.open_iff i).mpr u)]
  exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
