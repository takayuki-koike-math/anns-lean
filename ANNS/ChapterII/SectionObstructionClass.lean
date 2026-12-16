module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS II.3.61, II.3.80, II.3.108. The obstruction to lifting a global section as an element of derived module cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Obstruction

universe u
open OrderedCech OrderedCech.Comparison Underlying
attribute [local instance] has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {C T : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) {ι : Type u} {U : ι → Opens X}


abbrev Γ (M : SheafOfModules.{u} R) := M.val.obj (op ⊤)

def obstruction : Γ C.X₃ ⟶ (D R 1).obj C.X₁ :=
  connectingZero (SheafOfModules.evaluation.{u} R (op ⊤)) h

theorem zero_iff (s : Γ C.X₃) :
    obstruction h s = 0 ↔ ∃ t : Γ C.X₂, C.g.val.app (op ⊤) t = s := by
  obtain ⟨hz,he⟩ := (proposition_3_47_iii_zero (SheafOfModules.evaluation R (op ⊤)) h).2.2.1
  refine ⟨(ShortComplex.moduleCat_exact_iff _).mp he s,?_⟩
  rintro ⟨t,rfl⟩
  exact ConcreteCategory.congr_hom hz t

theorem natural (ht : T.ShortExact) (φ : C ⟶ T) (s : Γ C.X₃) :
    (D R 1).map φ.τ₁ (obstruction h s) =
      obstruction ht (φ.τ₃.val.app (op ⊤) s) :=
  ConcreteCategory.congr_hom (proposition_3_47_iii_zero_naturality
    (SheafOfModules.evaluation R (op ⊤)) h ht φ) s

theorem compare (s : Γ C.X₃) :
    Underlying.compare C.X₁ 1 (obstruction h s) =
      connectingS (forgetExact h) 0 ((Sheaf.H.equiv₀ (C.map (forgetAb R)).X₃
        (isTerminalTop (α := Opens X))).symm s) := by
  let E := SheafOfModules.evaluation.{u} R (op ⊤)
  let x := (E.toRightDerivedZero.app C.X₃) s
  have he : Underlying.compare C.X₃ 0 x =
      (Sheaf.H.equiv₀ ((forgetAb R).obj C.X₃) (isTerminalTop (α := Opens X))).symm s := by
    exact congrArg (Sheaf.H.equiv₀ _ _).symm
      (ConcreteCategory.congr_hom ((sheafCohomology_zero X R ⊤).app C.X₃).inv_hom_id s)
  exact (compare_δ h 0 x).trans (congrArg (δ' h 0) he)

end ANNS.ChapterII.SheafModules.Obstruction
