module

public import ANNS.ChapterII.DerivedSquareClasses

/-! # ANNS II.3.49, II.3.74. Connecting morphisms computed on a cover by generalized elements. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]

variable (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (K : CochainComplex E ℕ)

variable {S : ShortComplex (CochainComplex E ℕ)} (hS : S.ShortExact)

include hS in
/-- No splitting hypothesis. The lift exists after an epimorphic
base change of the object of cycles. -/
theorem lift_epi (i : ℕ) :
    ∃ (Z : E) (x₃ : Z ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i (i+1) = 0)
      (x₂ : Z ⟶ S.X₂.X i) (x₁ : Z ⟶ S.X₁.X (i+1)),
      x₂ ≫ S.g.f i = x₃ ∧ x₁ ≫ S.f.f (i+1) = x₂ ≫ S.X₂.d i (i+1) ∧
      Epi (S.X₃.liftCycles x₃ (i+1) (by simp) hx₃) := by
  have := hS.epi_g
  have := hS.mono_f
  let r := pullback.fst (S.X₃.iCycles i) (S.g.f i)
  let x₂ := pullback.snd (S.X₃.iCycles i) (S.g.f i)
  have hr : Epi r := by unfold r; infer_instance
  have h₂ : x₂ ≫ S.g.f i = r ≫ S.X₃.iCycles i := pullback.condition.symm
  have hz : (r ≫ S.X₃.iCycles i) ≫ S.X₃.d i (i+1) = 0 := by
    rw [Category.assoc,iCycles_d,comp_zero]
  have hw : (x₂ ≫ S.X₂.d i (i+1)) ≫ S.g.f (i+1) = 0 := by
    rw [Category.assoc,← S.g.comm,← Category.assoc,h₂,hz]
  have hs := hS.map_of_exact (eval E (ComplexShape.up ℕ) (i+1))
  have := hs.mono_f
  refine ⟨_,_,hz,x₂,hs.exact.lift (x₂ ≫ S.X₂.d i (i+1)) hw,h₂,
    hs.exact.lift_f _ _,?_⟩
  have he : S.X₃.liftCycles (r ≫ S.X₃.iCycles i) (i+1) (by simp) hz = r := by
    rw [← cancel_mono (S.X₃.iCycles i),liftCycles_i]
  rwa [he]

include hS in
theorem map_short :
    (S.map (P.mapHomologicalComplex _)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact (hS.map_of_exact (eval E (ComplexShape.up ℕ) i)).map_of_exact P

end ANNS.ChapterII.DerivedSquare
