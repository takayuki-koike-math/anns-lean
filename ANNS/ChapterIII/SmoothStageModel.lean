module

public import ANNS.ChapterIII.SmoothStageComparison

/-! # ANNS III.2.71–72. The product of the identity and the blow-up of the origin -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


abbrev affine (r : ℕ) := model (⊤ : Opens (H r))
def originPoint (n : ℕ) : (⊤ : Opens (H (n+1))) := ⟨0,trivial⟩
abbrev standard (n : ℕ) := Coordinates.centered (originPoint n)
abbrev totalModel (n : ℕ) := (standard n).atlas.object

variable (P : Data (affine m) (affine (n+1)))
variable (Q : Data (affine m) (totalModel n))

theorem affine_manifold (r : ℕ) : IsComplexManifold (affine r) :=
  example_2_3_domain _

theorem factors (m n : ℕ) :
    Nonempty (Data (affine m) (affine (n+1))) ∧
    Nonempty (Data (affine m) (totalModel n)) := by
  have h := example_2_31_i (affine_manifold m)
  have hr := Components.manifold_reduced (affine_manifold m)
  have a := point_over (standard n)
  exact ⟨exists_data h hr a.target a.targetReduced,exists_data h hr a.source a.sourceReduced⟩

def axis : Set P.obj.space := P.right.val.base ⁻¹' {originPoint n}

def project : Q.obj ⟶ P.obj := P.change Q (standard n).morphism

theorem model_blowup : BlowsUp (vanishing P.obj (axis P)) (project P Q) := by
  have a := point_over (standard n)
  have hf := P.fiber_ideal (example_2_31_i (affine_manifold m))
    (Components.manifold_reduced (affine_manifold m)) a.target a.analytic
  rw [axis,← hf]
  exact P.blowsUp Q (Coordinates.point_universal (originPoint n))

theorem inverse_axis :
    (project P Q).val.base ⁻¹' axis P = Q.right.val.base ⁻¹' (standard n).divisor := by
  ext z
  change P.right.val.base ((P.change Q (standard n).morphism).val.base z) = originPoint n ↔
    (standard n).morphism.val.base (Q.right.val.base z) = originPoint n
  exact iff_of_eq (congrArg (· = originPoint n)
    (congrArg (fun f : Q.obj ⟶ affine (n+1) => f.val.base z)
      (P.change_right Q (standard n).morphism)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
