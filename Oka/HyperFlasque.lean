module

public import Oka.HyperAdapted
public import Oka.ModuleFlasque
public import Oka.GrauertClasses

/-! Flasque module sheaves form an adapted class over every ringed space. -/

@[expose] public section
noncomputable section
open Set TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.Grauert
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 172000
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {A B : SheafOfModules.{0} R} {U V : Opens X}

abbrev Flasque (M : SheafOfModules.{0} R) : Prop :=
  TopCat.Sheaf.IsFlasque (under M)

theorem flasque_extend (h : Flasque A) (i : V ≤ U) :
    Function.Surjective (rst A i) :=
  (AddCommGrpCat.epi_iff_surjective ((under A).obj.map (homOfLE i).op)).mp
    (h.epi (homOfLE i).op)

theorem flasque_of_iso (e : A ≅ B) (h : Flasque B) : Flasque A where
  epi {U V} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    change Function.Surjective (rst A i.unop.le)
    intro s
    obtain ⟨t,ht⟩ := flasque_extend h i.unop.le (action e.hom V.unop s)
    refine ⟨action e.inv U.unop t,?_⟩
    rw [← action_res,ht,action_comp,e.hom_inv_id]
    rfl

theorem flasque_sum (h : Flasque A) (k : Flasque B) : Flasque (A ⊞ B) where
  epi {U V} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    change Function.Surjective (rst (A ⊞ B) i.unop.le)
    intro s
    obtain ⟨t,ht⟩ := flasque_extend h i.unop.le (action biprod.fst V.unop s)
    obtain ⟨u,hu⟩ := flasque_extend k i.unop.le (action biprod.snd V.unop s)
    refine ⟨action biprod.inl U.unop t + action biprod.inr U.unop u,?_⟩
    have add (x y : Sec (A ⊞ B) U.unop) :
        rst (A ⊞ B) i.unop.le (x+y) = rst (A ⊞ B) i.unop.le x + rst (A ⊞ B) i.unop.le y :=
      map_add _ _ _
    rw [add,← action_res,← action_res,ht,hu,action_comp,action_comp]
    exact congrArg (fun f : (A ⊞ B) ⟶ (A ⊞ B) => action f V.unop s) biprod.total

theorem flasque_adapted : Adapted (Flasque (R := R)) where
  of_iso := flasque_of_iso
  inj _ := Grauert.flasque _
  sum h _ := flasque_sum h (Grauert.flasque _)
  quot {S} e h k := by
    let _ : TopCat.Sheaf.IsFlasque ((S.map (SheafOfModules.toSheaf R)).X₁) := h
    let _ : TopCat.Sheaf.IsFlasque ((S.map (SheafOfModules.toSheaf R)).X₂) := k
    exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (under_exact e)
end Oka.Grauert.Hyper
