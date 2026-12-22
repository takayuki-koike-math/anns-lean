module

public import ANNS.ChapterIII.HomologyNested

/-! # Passing finite images through Mayer–Vietoris without a good cover -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.FiniteHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Simplicial

variable {S : SSet.{0}} {A B A' B' L : S.Subcomplex}

theorem sides (s : A ⊔ B ≤ L) (n : ℕ)
    (ha : FiniteImage (induced (le_sup_left.trans s) n))
    (hb : FiniteImage (induced (le_sup_right.trans s) n)) :
    FiniteImage (homologyMap (sequence coeff.{0} A B).g n ≫ induced s n) := by
  let C := chains coeff.{0} A
  let D := chains coeff.{0} B
  let u := homologyMap (sequence coeff.{0} A B).g n ≫ induced s n
  have h : (homologyMap (biprod.fst : C ⊞ D ⟶ C) n ≫ homologyMap biprod.inl n) +
      (homologyMap (biprod.snd : C ⊞ D ⟶ D) n ≫ homologyMap biprod.inr n) =
        𝟙 ((C ⊞ D).homology n) := by
    rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_add,biprod.total,homologyMap_id]
  have h₁ : homologyMap (biprod.inl : C ⟶ C ⊞ D) n ≫ u =
      induced (le_sup_left.trans s) n := by
    dsimp only [u]
    rw [← Category.assoc,← homologyMap_comp]
    have he : (biprod.inl : C ⟶ C ⊞ D) ≫ (sequence coeff.{0} A B).g =
        fstOut coeff.{0} A B := biprod.inl_desc _ _
    rw [he]
    exact induced_comp _ _ _
  have h₂ : homologyMap (biprod.inr : D ⟶ C ⊞ D) n ≫ u =
      induced (le_sup_right.trans s) n := by
    dsimp only [u]
    rw [← Category.assoc,← homologyMap_comp]
    have he : (biprod.inr : D ⟶ C ⊞ D) ≫ (sequence coeff.{0} A B).g =
        sndOut coeff.{0} A B := biprod.inr_desc _ _
    rw [he]
    exact induced_comp _ _ _
  apply Submodule.FG.of_le (Submodule.FG.sup ha hb)
  rintro _ ⟨x,rfl⟩
  have he := congrArg (fun z => z ≫ u) h
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,h₁,h₂,Category.id_comp] at he
  exact Submodule.mem_sup.mpr ⟨_,⟨homologyMap (biprod.fst : C ⊞ D ⟶ C) n x,rfl⟩,
      _,⟨homologyMap (biprod.snd : C ⊞ D ⟶ D) n x,rfl⟩,ConcreteCategory.congr_hom he x⟩

/-- In degree n+1 one only needs finite generation on the image
of the inclusion of overlaps in degree n. -/
theorem nested_union (a : A ≤ A') (b : B ≤ B') (s : A' ⊔ B' ≤ L) (q : ℕ)
    (ha : FiniteImage (induced (le_sup_left.trans s) q))
    (hb : FiniteImage (induced (le_sup_right.trans s) q))
    (hi : ∀ n,q = n+1 → FiniteImage (induced (inf_le_inf a b) n)) :
    FiniteImage (induced ((sup_le_sup a b).trans s) q) := by
  rw [← induced_comp (sup_le_sup a b) s]
  have he := shortExact coeff.{0} A' B'
  cases q with
  | zero =>
    have := he.epi_g
    have := epi_homologyMap_of_epi_of_not_rel (sequence coeff.{0} A' B').g 0 (by simp)
    exact FiniteImage.pre _ (FiniteImage.of_epi (sides s _ ha hb))
  | succ n =>
    apply FiniteImage.bridge (he.homology_exact₃ (n+1) n rfl).moduleCat_range_eq_ker _ (sides s _ ha hb)
    change FiniteImage (induced (sup_le_sup a b) (n+1) ≫ connect coeff.{0} A' B' n)
    rw [← connecting a b n]
    exact FiniteImage.pre _ (hi n rfl)

end ANNS.ChapterIII.FiniteHomology
