module

public import ANNS.ChapterI.MVCover
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! # ANNS III.2.56. Finite generation along the homology sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
namespace ANNS.ChapterIII.FiniteHomology

open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Classical Simplicial

variable {X : Type} [TopologicalSpace X]

variable {A B : ModuleCat.{0} ℤ}

theorem along (e : A ≅ B) (ha : Module.Finite ℤ A) : Module.Finite ℤ B :=
  Module.Finite.of_surjective e.hom.hom (ModuleCat.epi_iff_surjective e.hom |>.mp inferInstance)

theorem vanishing (h : IsZero A) : Module.Finite ℤ A := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

theorem extension {S : ShortComplex (ModuleCat.{0} ℤ)} (h : S.Exact)
    (ha : Module.Finite ℤ S.X₁) (hb : Module.Finite ℤ S.X₃) : Module.Finite ℤ S.X₂ := by
  refine ⟨?_⟩
  apply Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← h.moduleCat_range_eq_ker]
    exact Submodule.fg_range _

theorem middle {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (n : ℕ)
    (hc : Module.Finite ℤ (C.homology n)) (hd : Module.Finite ℤ (D.homology n)) :
    Module.Finite ℤ ((C ⊞ D).homology n) := by
  let a := (homologyMap (biprod.inl : C ⟶ C ⊞ D) n).hom
  let b := (homologyMap (biprod.inr : D ⟶ C ⊞ D) n).hom
  have he : (homologyMap (biprod.fst : C ⊞ D ⟶ C) n ≫ homologyMap biprod.inl n) +
      (homologyMap (biprod.snd : C ⊞ D ⟶ D) n ≫ homologyMap biprod.inr n) =
        𝟙 ((C ⊞ D).homology n) := by
    rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_add,biprod.total,homologyMap_id]
  have hr : a.range ⊔ b.range = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨_,⟨homologyMap (biprod.fst : C ⊞ D ⟶ C) n x,rfl⟩,
      _,⟨homologyMap (biprod.snd : C ⊞ D ⟶ D) n x,rfl⟩,ConcreteCategory.congr_hom he x⟩
  exact ⟨hr ▸ (Submodule.fg_range a).sup (Submodule.fg_range b)⟩

end ANNS.ChapterIII.FiniteHomology
