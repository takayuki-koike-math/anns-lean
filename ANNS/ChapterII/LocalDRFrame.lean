module

public import ANNS.ChapterII.LocalDRFlat

/-! # ANNS II.3.65, II.3.73. A nonvanishing flat frame induces a morphism of locally constant module sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram

variable (D : Diagram E X)

/-- Actual closed sections on opens, with the restriction maps retained. -/
abbrev Closed (U : Opens X) := ((D.d 0).component U).ker

def sectionsEquiv (U : Opens X) : Sec (Coeff X) D.H0 U ≃+ D.Closed U := by
  let f : Sec (Coeff X) D.H0 U →+ D.Closed U :=
    { toFun s := ⟨D.value s,D.value_closed s⟩
      map_zero' := Subtype.ext (map_zero (D.ι.val.app (op U)).hom)
      map_add' s t := Subtype.ext (map_add (D.ι.val.app (op U)).hom s t) }
  exact AddEquiv.ofBijective f ⟨fun _ _ h ↦ D.value_injective U (congrArg Subtype.val h),
    fun s ↦ by
      obtain ⟨t,ht⟩ := (D.value_range _).mpr s.property
      exact ⟨t,Subtype.ext ht⟩⟩

theorem sectionsEquiv_val (s : Sec (Coeff X) D.H0 U) :
    (D.sectionsEquiv U s).val = D.value s := rfl

structure Frame where
  sec : ∀ U, D.Closed U
  res : ∀ {V U} (i : V ≤ U), (D.P 0).restriction V U i (sec U).val = (sec V).val
  nonzero : ∀ U : Opens X, (U : Set X).Nonempty → (sec U).val ≠ 0

namespace Frame
variable {D} (s : D.Frame)

def family : D.H0.sections :=
  PresheafOfModules.sectionsMk (fun U ↦ (D.sectionsEquiv U.unop).symm (s.sec U.unop)) (by
    intro U V i
    apply D.value_injective V.unop
    refine (D.value_res i.unop.le _).trans ?_
    rw [← sectionsEquiv_val,AddEquiv.apply_symm_apply,← sectionsEquiv_val,
      AddEquiv.apply_symm_apply,s.res])

def map : Regular (Coeff X) ⟶ D.H0 := D.H0.unitHomEquiv.symm s.family

theorem map_value (U : Opens X) (f : (localValues X ⊤).ring U) :
    D.value (U := U) (s.map.val.app (op U) f) = (D.w 0).locScale U f (s.sec U).val := by
  have he : D.value (U := U) (s.family.val (op U)) = (s.sec U).val :=
    congrArg Subtype.val ((D.sectionsEquiv U).apply_symm_apply (s.sec U))
  let t : Sec (Coeff X) D.H0 U := s.family.val (op U)
  let g : (Coeff X).obj.obj (op U) := f
  change (D.ι.val.app (op U)).hom (g • t) = _
  rw [map_smul]
  exact congrArg ((D.w 0).locScale U f) he

theorem map_const (U : Opens X) (f : (localValues X ⊤).ring U) (z : ℂ)
    (h : ∀ x, f.val x = z) :
    D.value (U := U) (s.map.val.app (op U) f) = z • (s.sec U).val := by
  rw [map_value]
  exact (D.w 0).scale_const _ ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op U) f) z h _

end Frame
end Diagram

end ANNS.ChapterII.LocalDeRham
