module

public import ANNS.ChapterIII.FlatLineGluing
public import ANNS.ChapterIII.UnitaryGluing
public import ANNS.ChapterIII.UnitaryFlatLines

/-! # ANNS V.4.7. The glued line has the prescribed flat frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2910000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle ComplexTangent
open Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] (A : Atlas X)
variable {n : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {ρ τ : J → J → X → ℂ}
open AlgebraicGeometry ANNS.ChapterII.Ringed RankDescent Descent Descent.Frame
open InternalHom (space)
open scoped Matrix Bundle
namespace Flat
variable (h : Flat U ρ)
open GeometricDescent Matrix
variable (cover : iSup U = ⊤)

abbrev line := Gluing.bundle (A := A) (h.descent A cover)

theorem transition (i j : J) {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
    ((h.line A cover).transition i j x).val = (fun _ _ : Fin 1 => ρ i j x) := by
  let D := h.descent A cover
  have eq : ((h.line A cover).transition i j x).val =
      (evaluateOn A.functions (D.matrix i j) x).val := by
    apply Matrix.ext_of_mulVec_single
    intro l
    let v : H 1 := Pi.single l 1
    have he := (h.line A cover).toAtlas.transition_formula i j x hi hj v
    exact congrArg Prod.snd (he.symm.trans (Gluing.transition (A := A) D i j x hi hj v))
  rw [eq,evaluateOn_mem _ (show x ∈ D.U i ⊓ D.U j from ⟨hi,hj⟩)]
  apply Matrix.ext
  intro k l
  rfl

theorem unitary : (h.line A cover).IsUnitaryFlat := by
  intro i j
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have hp := h.constant i j y.val y.property.1 y.property.2
    filter_upwards [(continuous_subtypeVal.continuousAt (x := y)).eventually hp] with z hz
    rw [h.transition A cover i j z.property.1 z.property.2,
      h.transition A cover i j y.property.1 y.property.2]
    exact congrArg (fun w => (fun _ _ : Fin 1 => w)) hz
  · intro y
    rw [h.transition A cover i j y.property.1 y.property.2]
    exact AnalyticGeometry.SpaceBundle.Flat.one_by_one _ (h.unit i j _ y.property.1 y.property.2)

end Flat

end ANNS.ChapterIII.FlatPrimitive
