module

public import ANNS.ChapterIII.LocalCrossingSize

/-! # ANNS III.2.71–72. Tracking the old and new exceptional hypersurfaces across every open chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

variable {u : L ⟶ a.ambient}
    {q : unionSpace (upstairs u a.walls a.parts) (carried a.parts) ⟶ a.obj}

def newMarks (π : T ⟶ R) (Z : Set R.space) (E : σ → Set R.space) : Option σ → Set T.space
  | none => π.val.base ⁻¹' Z
  | some j => π.val.base ⁻¹' E j

def extendSide (s : σ ↪ ι) : Option σ ↪ Option ι :=
  ⟨Option.map s,by
    rintro (_|i) (_|j) he
    · rfl
    · cases he
    · cases he
    exact congrArg some (s.injective (Option.some.inj he))⟩

theorem Piece.apart_up (j : Option σ) : extendSide a.side j ∉ carried a.parts := by
  cases j with
  | none => exact none_carried
  | some j => exact fun h => a.apart j (some_carried.mp h)

theorem Piece.sides (hc : a.parts.Nonempty) (d : Stage u (stratum a.walls a.parts))
    (eq : q ≫ embed a.walls a.parts = embed (upstairs u a.walls a.parts) (carried a.parts) ≫ u)
    (t : IdentityGluing.Square a.enter q π)
    (he : a.enter.val.base ⁻¹' Z = Separation.center a.walls a.parts a.parts) (j : Option σ) :
    t.lift.val.base ⁻¹' newMarks π Z E j =
      (embed (upstairs u a.walls a.parts) (carried a.parts)).val.base ⁻¹'
        upstairs u a.walls a.parts (extendSide a.side j) := by
  ext z
  have hp : (embed a.walls a.parts).val.base (q.val.base z) =
      u.val.base ((embed (upstairs u a.walls a.parts) (carried a.parts)).val.base z) :=
    map_comp _ _ eq z
  cases j with
  | none =>
    change π.val.base (t.lift.val.base z) ∈ Z ↔ _
    rw [t.point]
    exact (Set.ext_iff.mp he _).trans
      (Iff.of_eq (congrArg (fun y => y ∈ stratum a.walls a.parts) hp))
  | some j =>
    change π.val.base (t.lift.val.base z) ∈ E j ↔ _
    rw [t.point]
    exact (Set.ext_iff.mp (a.marks j) _).trans
      ((Iff.of_eq (congrArg (fun y => y ∈ a.walls (a.side j)) hp)).trans
        (Set.ext_iff.mp (a.good.unchanged hc (universal d) (a.apart j)) _))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
