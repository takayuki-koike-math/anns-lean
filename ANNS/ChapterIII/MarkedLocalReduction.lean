module

public import ANNS.ChapterIII.MarkedDimensionDrop

/-! # ANNS III.2.71–72. A lower-dimensional marked ideal at every point of positive finite order -/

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
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

theorem local_reduction (g : IsComplexManifold R) (hd : ModeledAt R x (d+1))
    (o : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (N : FiniteIdeal T) (y : N.ideal.base),
      let h := OpenRestriction.manifold i g
      let P := ((A.pull i).coefficient h n).pull N.ideal.inclusionMap
      i.val.base y.val = x ∧ Contact h (A.pull i) n N ∧
      IsComplexManifold N.ideal.object ∧ ModeledAt N.ideal.object y d ∧
      y ∈ locus P.ideal (factorial (n+1)) ∧
      (locus P.ideal (factorial (n+1)) = univ → Clears (A.pull i) (n+1) univ 1) ∧
      ∀ (K : Set T.space) (k : ℕ), Clears P (factorial (n+1))
        (N.ideal.inclusionMap.val.base ⁻¹' K) k → Clears (A.pull i) (n+1) K k := by
  have o' : SurfaceDescent.HasOrder (A.atPoint x) (1+n) := Nat.add_comm n 1 ▸ o
  obtain ⟨T,i,hi,N,y,hy,w,j⟩ := local_contact g (A := A) (x := x) (n := n) o'
  let z : N.ideal.base := ⟨y,j⟩
  have c := CoefficientTransform.start w
  have t : ModeledAt T y (d+1) := (ModeledAt.open_iff i).mp (by rwa [hy])
  refine ⟨T,i,hi,N,z,hy,w,c.space,c.equation.dim (OpenRestriction.manifold i g) z t,
    ?_,c.full,fun _ _ => c.clears⟩
  rw [c.trace]
  change y ∈ locus (extendIdeal i A.ideal) (n+1)
  rw [locus_open,mem_preimage,hy]
  exact o.bound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
