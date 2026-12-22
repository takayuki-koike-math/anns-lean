module

public import ANNS.ChapterIII.MarkedInducedBlowup

/-! # ANNS III.2.71–72. Lifting a permissible centre and identifying the coefficient ideal after the blowup -/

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

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem induced (w : Smooth M.ideal.object W) (hw : Dense Wᶜ)
    (u : AlongCenter (C.pull M.ideal.inclusionMap).ideal W (factorial (n+1)))
    (b : Stage π (M.ideal.inclusionMap.val.base '' W)) :
    let a := (c.centre w).mp u
    let N := M.up b (c.along_contact a)
    let E := C.up b (c.along_coefficient b.smooth a)
    ∃ (q : N.ideal.object ⟶ M.ideal.object) (t : Stage q W),
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      E.pull N.ideal.inclusionMap = (C.pull M.ideal.inclusionMap).up t u := by
  obtain ⟨q,e,t⟩ := c.equation.induced c.manifold w hw b (c.along_contact ((c.centre w).mp u))
  exact ⟨q,t,e,FiniteIdeal.up_closed M.ideal.presentation (image_subset_range _ _)
    (inside_preimage M W) e b t _ u⟩

theorem lift (w : Smooth M.ideal.object W) (hw : Dense Wᶜ)
    (u : AlongCenter (C.pull M.ideal.inclusionMap).ideal W (factorial (n+1))) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (b : Stage π (M.ideal.inclusionMap.val.base '' W))
      (a : AlongCenter A.ideal (M.ideal.inclusionMap.val.base '' W) (n+1))
      (N E : FiniteIdeal T) (q : N.ideal.object ⟶ M.ideal.object) (t : Stage q W),
      CoefficientTransform (A.up b a) n N E ∧
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      E.pull N.ideal.inclusionMap = (C.pull M.ideal.inclusionMap).up t u := by
  obtain ⟨T,π,b,_⟩ := RegularCenter.step c.manifold (smooth_image M w)
    (c.dense.mono (compl_subset_compl.mpr (inside_ambient M W)))
  obtain ⟨q,t,e,hE⟩ := c.induced w hw u b
  exact ⟨T,π,b,_,_,_,q,t,c.up b ((c.centre w).mp u),e,hE⟩

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
