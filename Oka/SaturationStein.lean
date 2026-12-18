module

public import Oka.SaturationGerms

/-! Cartan A yields an order isomorphism from saturated global submodules to coherent subsheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

variable (hK : Coherent S K.toSheafOfModules)
include hK D H

theorem global_generators (p : Y) : Uniformity.stalkImage c K p = localSpan c (values K) p := by
  let _ := structureAt c K.toSheafOfModules p
  let _ := structureAt c M p
  have e := Uniformity.image_span c K.ι (id : Sec K.toSheafOfModules ⊤ → _)
    (show p ∈ (⊤ : Opens Y) from trivial)
  change (Uniformity.spanOf c (id : Sec K.toSheafOfModules ⊤ → _) p).map _ = _ at e
  rw [Uniformity.stein_span D c H hK p,← LinearMap.range_eq_map] at e
  exact e

include c b hM in
theorem recover : associated (values K) = K := by
  refine le_antisymm (counit K) ((Uniformity.le_iff c).mpr ?_)
  intro x
  rw [stalk_eq D c _ b hM,global_generators D c K H hK]

omit hK
include c b hM

theorem values_le_iff (hL : Coherent S L.toSheafOfModules) :
    values L ≤ values K ↔ L ≤ K := by
  rw [← adjoint,recover D c L b H hM hL]

def correspondence :
    {P : Submodule (Coeff S ⊤) (Sec M ⊤) // Saturated P} ≃o
      {K : M.Submodule // Coherent S K.toSheafOfModules} where
  toFun P := ⟨associated P.val,coherent D c P.val b hM⟩
  invFun K := ⟨values K.val,saturated_values K.val⟩
  left_inv P := Subtype.ext P.property
  right_inv K := Subtype.ext (recover D c K.val b H hM K.property)
  map_rel_iff' := by
    intro P Q
    change associated P.val ≤ associated Q.val ↔ P.val ≤ Q.val
    rw [adjoint,show values (associated Q.val) = Q.val from Q.property]
end Oka.Grauert.Saturation
