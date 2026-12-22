module

public import ANNS.ChapterIII.MarkedClopenCentre
public import ANNS.ChapterIII.SmoothStageComparison

/-! # ANNS III.2.71–72. Controlled transforms and comparison of blowups under a change of representative -/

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

theorem FiniteIdeal.up_square [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i q π)
    (b : Stage π Z) (t : Stage q W) (f : G = A.pull i) (z : W = i.val.base ⁻¹' Z)
    (a : AlongCenter A.ideal Z n) (v : AlongCenter G.ideal W n) :
    G.up t v = (A.up b a).pull D.lift := by
  subst G W
  apply FiniteIdeal.ext
  intro x
  change (control q _ (extendIdeal i A.ideal) n).atPoint x =
    (extendIdeal D.lift (control π Z A.ideal n)).atPoint x
  rw [a.square A.finite b D]

theorem compare_stage (e : S ≅ R) (b : Stage π Z) (t : Stage q W)
    (v : W = e.hom.val.base ⁻¹' Z) :
    ∃ u : L ≅ T, u.hom ≫ π = q ≫ e.hom ∧
      ∀ {A : FiniteIdeal R} {G : FiniteIdeal S} {n : ℕ},
        G = A.pull e.hom → ∀ (a : AlongCenter A.ideal Z n) (g : AlongCenter G.ideal W n),
          G.up t g = (A.up b a).pull u.hom := by
  let _ := iso_open e
  have hq : BlowsUp (extendIdeal e.hom (vanishing R Z)) q := by
    rw [IdentityGluing.vanishing_pull,← v]
    exact RegularCenter.universal t
  obtain ⟨D⟩ := RegularCenter.comparison (RegularCenter.universal b) e.hom hq
  have full : range D.lift.val.base = univ := by
    rw [D.full,show range e.hom.val.base = univ from
      (underlyingHomeo e).surjective.range_eq,preimage_univ]
  obtain ⟨u,hu⟩ := onto_iso D.lift (range_eq_univ.mp full)
  refine ⟨u,by rw [hu,D.comm],?_⟩
  intro A G n h a g
  rw [hu]
  exact FiniteIdeal.up_square D b t h v a g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
