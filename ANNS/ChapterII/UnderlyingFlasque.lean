module

public import ANNS.ChapterII.FlabbyModuleSheaves
public import ANNS.ChapterII.CechShiftSequence

/-! # ANNS II.3.66. The additive acyclicity of flabby sheaves, using the Ext definition of H. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}


theorem injective_flasque (F : AbSheaf X) [Injective F] : TopCat.Sheaf.IsFlasque F := by
  classical
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro s
  let z := (germs F).hom.app V s
  let t : (allGerms F).obj.obj U := fun x ↦ if h : x.val ∈ V.unop then z ⟨x.val,h⟩ else 0
  have ht : (allGerms F).obj.map i t = z := by
    funext x
    exact dite_eq_left x.property
  refine ⟨(retract F).hom.app U t,?_⟩
  rw [← ConcreteCategory.comp_apply,← (retract F).hom.naturality,ConcreteCategory.comp_apply,ht]
  exact ConcreteCategory.congr_hom
    (congrArg (fun a : F ⟶ F ↦ a.hom.app V) (germs_retract F)) s

theorem flasque_first {S : ShortComplex (AbSheaf X)} (h : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] [Injective S.X₂] (z : Hs S.X₁ 1) : z = 0 := by
  obtain ⟨v,rfl⟩ := connectingS_surj h 0 z
  let e := Sheaf.H.equiv₀.{u} S.X₃ (isTerminalTop (α := Opens X))
  have surj : Function.Surjective (S.g.hom.app (op ⊤)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp (TopCat.Sheaf.IsFlasque.epi_of_shortExact h)
  obtain ⟨t,ht⟩ := surj (e v)
  rw [← e.symm_apply_apply v,← ht]
  unfold e
  rw [← Sheaf.H.equiv₀_symm_naturality]
  apply connectingS_zero

theorem flasque_zero (F : AbSheaf X) [TopCat.Sheaf.IsFlasque F] (n : ℕ)
    (z : Hs F (n+1)) : z = 0 := by
  induction n generalizing F with
  | zero => exact flasque_first (seq F) z
  | succ n ih =>
    have : TopCat.Sheaf.IsFlasque (row F).X₂ := injective_flasque _
    have : TopCat.Sheaf.IsFlasque (row F).X₃ :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (seq F)
    obtain ⟨a,rfl⟩ := connectingS_surj (seq F) (n+1) z
    rw [ih _ a,map_zero]

end ANNS.ChapterII.Underlying
