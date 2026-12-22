module

public import ANNS.ChapterIII.MarkedFullOpen

/-! # ANNS III.2.71–72. Restriction of every full-centre step to maximal contact -/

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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

theorem smooth_trace (M : FiniteIdeal R) {W : Set M.ideal.object.space}
    (w : AnalyticSubset M.ideal.object W)
    (v : Smooth R (M.ideal.inclusionMap.val.base '' W)) : Smooth M.ideal.object W := by
  refine ⟨w,?_⟩
  intro x hx
  obtain ⟨k,t⟩ := v.2 _ (mem_image_of_mem _ hx)
  exact ⟨k,(SmoothLocus.closed_iff M.ideal W x).mp t⟩

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem smooth_iff :
    Smooth R (locus A.ideal (n+1)) ↔
      Smooth M.ideal.object (locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1))) := by
  rw [← c.image]
  exact ⟨smooth_trace M (analytic_locus c.space (C.pull _).finite _),smooth_image M⟩

theorem induced_at (b : Stage π Z) (a : AlongCenter A.ideal Z (n+1))
    (w : Smooth M.ideal.object W) (hw : Dense Wᶜ)
    (u : AlongCenter (C.pull M.ideal.inclusionMap).ideal W (factorial (n+1)))
    (e : Z = M.ideal.inclusionMap.val.base '' W) :
    let N := M.up b (c.along_contact a)
    let E := C.up b (c.along_coefficient b.smooth a)
    ∃ (q : N.ideal.object ⟶ M.ideal.object) (t : Stage q W),
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      E.pull N.ideal.inclusionMap = (C.pull M.ideal.inclusionMap).up t u := by
  subst Z
  exact c.induced w hw u b

theorem induced_full (b : Stage π (locus A.ideal (n+1)))
    (a : AlongCenter A.ideal (locus A.ideal (n+1)) (n+1))
    (hw : Dense (locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)))ᶜ) :
    let N := M.up b (c.along_contact a)
    let E := C.up b (c.along_coefficient b.smooth a)
    let P := C.pull M.ideal.inclusionMap
    let w := locus P.ideal (factorial (n+1))
    ∃ (q : N.ideal.object ⟶ M.ideal.object) (t : Stage q w)
      (u : AlongCenter P.ideal w (factorial (n+1))),
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      E.pull N.ideal.inclusionMap = P.up t u := by
  have z := c.smooth_iff.mp b.smooth
  have g := (centre_iff c.space (C.pull _).finite z).mpr (Subset.refl _)
  obtain ⟨q,t,e,H⟩ := c.induced_at b a z hw g c.image.symm
  exact ⟨q,t,g,e,H⟩

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
