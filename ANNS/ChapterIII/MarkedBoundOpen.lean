module

public import ANNS.ChapterIII.MarkedFullBound

/-! # ANNS III.2.71–72. Compatibility of the stopping bound with arbitrary open charts -/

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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

theorem FiniteIdeal.locus_pull (A : FiniteIdeal R) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (n : ℕ) :
    locus (A.pull i).ideal n = i.val.base ⁻¹' locus A.ideal n :=
  locus_open i _ n

theorem full_square [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i q π)
    (b : Stage π (locus A.ideal n)) (a : AlongCenter A.ideal (locus A.ideal n) n) :
    ∃ (t : Stage q (locus (A.pull i).ideal n))
      (u : AlongCenter (A.pull i).ideal (locus (A.pull i).ideal n) n),
      (A.pull i).up t u = (A.up b a).pull D.lift := by
  have e := A.locus_pull i n
  have t : Stage q (locus (A.pull i).ideal n) := e.symm ▸ stage_pull D b
  have u : AlongCenter (A.pull i).ideal (locus (A.pull i).ideal n) n := by
    rw [e]
    exact a.restrict i
  exact ⟨t,u,FiniteIdeal.up_square D b t rfl e a u⟩

theorem FullBound.of_open (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (v : FullBound (A.pull i) n W k) : FullBound A n (i.val.base '' W) k := by
  induction k generalizing R S with
  | zero =>
    rw [zero_iff,A.locus_pull] at v
    apply zero_iff.mpr
    intro x hx
    rintro ⟨y,hy,rfl⟩
    exact v (show y ∈ i.val.base ⁻¹' locus A.ideal n from hx) hy
  | succ k ih =>
    rw [FullBound]
    intro T π b a
    obtain ⟨L,q,⟨D⟩⟩ := inverse_image i π
    obtain ⟨t,u,e⟩ := full_square D b a
    have z := v.next t u
    rw [e] at z
    rw [← image_fiber D W]
    exact ih D.lift z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
