module

public import ANNS.ChapterIII.SmoothStageExceptional

/-! # ANNS III.2.71–72. The inverse image of an adapted chart is the full product model over that chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1980000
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


variable (P : Data (affine m) (affine (n+1)))
variable (Q : Data (affine m) (totalModel n))

variable (a : Form R Z x m (n+1))

def coordinates : model a.domain ⟶ P.obj :=
  P.enter (fullBlock a.domain) (𝟙 _) (𝟙 _)

theorem coordinates_open :
    LocallyRingedSpace.IsOpenImmersion (coordinates P a).val := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 _ : model (⊤ : Opens (H m)) ⟶ model (⊤ : Opens (H m))).val :=
    iso_open (Iso.refl (affine m))
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 _ : model (⊤ : Opens (H (n+1))) ⟶ model (⊤ : Opens (H (n+1)))).val :=
    iso_open (Iso.refl (affine (n+1)))
  exact P.enter_open (fullBlock a.domain) (𝟙 _) (𝟙 _)

theorem coordinates_set :
    a.map.val.base ⁻¹' Z = (coordinates P a).val.base ⁻¹' axis P := by
  ext z
  let b := fullBlock a.domain
  have h : P.right.val.base ((coordinates P a).val.base z) = b.snd.val.base z :=
    congrArg Prod.snd (P.enter_coords b (𝟙 _) (𝟙 _) z)
  change a.map.val.base z ∈ Z ↔ P.right.val.base ((coordinates P a).val.base z) = originPoint n
  rw [a.equation,h]
  exact ⟨fun e => Subtype.ext ((b.snd_base z).trans e),fun e =>
    (b.snd_base z).symm.trans (congrArg Subtype.val e)⟩

theorem model_ideal :
    extendIdeal a.map (vanishing R Z) =
      extendIdeal (coordinates P a) (vanishing P.obj (axis P)) := by
  let _ := coordinates_open P a
  rw [IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull,coordinates_set P a]

theorem model_squares (d : BlowsUp (vanishing R Z) π) :
    ∃ (C : LocRingSpC) (u : C ⟶ model a.domain),
      Nonempty (IdentityGluing.Square a.map u π) ∧
      Nonempty (IdentityGluing.Square (coordinates P a) u (project P Q)) := by
  let _ := coordinates_open P a
  exact common d (model_blowup P Q) a.map (coordinates P a) (model_ideal P a)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
