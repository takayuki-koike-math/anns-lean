module

public import ANNS.ChapterIII.ExceptionalCriterion
public import ANNS.ChapterIII.PshHolomorphicMap
public import ANNS.ChapterIII.PshImageGerm
public import ANNS.ChapterIII.PshSpaceOn

/-! # ANNS III.2.150–151. Restricting joint ambient extensions without losing strictness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter
open Plurisubharmonic Plurisubharmonic.Space
open Oka.Stein Oka.Grauert Oka.Transfer
open scoped Topology ContDiff
variable {X E : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {P : Condition E} {v : X → E}

/-- Passage from the double restriction to a single open set. -/
theorem nested (A : Functions X) (i : W ≤ U) :
    Oka.Grauert.Chart (onOpen (onOpen A U) (Open.down U W)) (onOpen A W)
      (fun x : Open.down U W => (⟨x.val.val,x.property⟩ : W)) := by
  let L := Open.down U W
  let j : L ≃ₜ W :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,i y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  refine ⟨j.isOpenEmbedding,?_,?_⟩
  · intro V P he b
    have k : Open.up U (Open.up L V) ≤ Open.up W P := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨j x,he hx,rfl⟩
    exact ⟨ρ A.R k b,fun _ _ => A.res k _ b⟩
  · intro V a
    let P : Opens W := ⟨j '' V,j.isOpenMap _ V.isOpen⟩
    have k : Open.up W P ≤ Open.up U (Open.up L V) := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨P,ρ A.R k a,rfl,fun x hx => ?_⟩
    exact (A.res k ⟨(j x).val,(Open.up_mem W (j x)).mpr hx⟩ a).symm

theorem restrict_at (x : U) (e : Extends A P v x.val) :
    Extends (onOpen A U) P (v ∘ Subtype.val) x := by
  obtain ⟨a,S,g,o,p,d,u⟩ := e
  let W := U ⊓ a.base
  let b := a.cut (show W ≤ a.base from inf_le_right) ⟨x.property,a.mem⟩
  have t := (nested A (show W ≤ U from inf_le_left)).presentation b.pres
  exact ⟨⟨Open.down U W,⟨x.property,a.mem⟩,a.dim,a.j ∘ Subtype.val,t⟩,S,g,o,p,d,
    u.comp_tendsto (continuous_subtypeVal.tendsto x)⟩

/-- Comparison is pointwise on all opens, before any choice of extension
    to an ambient Euclidean space. -/
def restore (Z : AnalyticSpace) :
    OkaSpace.analytic (OkaSpace.complex Z) ⟶ Z :=
  AnalyticSpace.ofValues (𝟙 _) (𝟙 Z.R)
    (fun P s z => (ThickModel.value_eq (R := OkaSpace.object Z) (U := P) z s
      (OkaSpace.complex Z)).trans (OkaSpace.section_value Z z s)) (fun _ => rfl)

theorem same (Z : AnalyticSpace) :
    SameFunctions Z.A (Potentials.base (OkaSpace.complex Z)) :=
  ⟨fun V s => ⟨pull (restore Z).hol.ringMap V s,fun z => (restore Z).hol.ev s z⟩,
   fun V s => ⟨pull (Exceptional.present Z).hol.ringMap V s,
     fun z => (Exceptional.present Z).hol.ev s z⟩⟩

open ANNS.ChapterII.Ringed Coherence
open Contraction (open_complex)

theorem open_restrict {R : LocRingSpC} (h : IsComplexSpace R) (U : Opens R.space)
    (x : U) {u : R.space → E} (e : Extends (Potentials.base h) P u x.val) :
    Extends (Potentials.base (open_complex h U)) P (u ∘ Subtype.val) x :=
  (same (AnalyticSpace.OpenPart.space (X := OkaSpace.analytic h) U)).iff_at.mp
    (restrict_at x e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion


