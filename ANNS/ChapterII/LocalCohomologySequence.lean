module

public import ANNS.ChapterII.SupportsComparison

/-! # ANNS II.3.71. The localization exact sequence on the derived groups -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace LocalSequence

open MayerVietoris HomologicalComplex

variable (U : Opens X) (F : SheafOfModules.{u} R)

abbrev sequence := seq R U (injectiveResolution F).cocomplex

theorem exact_on_injectives : (sequence R U F).ShortExact :=
  seq_exact R U _ (resolution_flabby R _)

def forgetSupport (S : Supports X) (n : ℕ) :
    (supportGroups R S n).obj F ⟶ (groups R ⊤ n).obj F :=
  (compare R S (injectiveResolution F) n).hom ≫
    homologyMap (includeComplex R S (injectiveResolution F).cocomplex) n ≫
      (comparison R (injectiveResolution F) ⊤ n).inv

def δ (n : ℕ) :
    (groups R U n).obj F ⟶ (supportGroups R (off U) (n+1)).obj F :=
  (comparison R (injectiveResolution F) U n).hom ≫
    (exact_on_injectives R U F).δ n (n+1) rfl ≫
      (compare R (off U) (injectiveResolution F) (n+1)).inv

theorem cmp₁ (n : ℕ) :
    forgetSupport R F (off U) n ≫ (comparison R (injectiveResolution F) ⊤ n).hom =
    (compare R (off U) (injectiveResolution F) n).hom ≫ homologyMap (sequence R U F).f n := by
  unfold forgetSupport
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem cmp₂ (n : ℕ) :
    restrictH R F (le_top : U ≤ ⊤) n ≫ (comparison R (injectiveResolution F) U n).hom =
    (comparison R (injectiveResolution F) ⊤ n).hom ≫ homologyMap (sequence R U F).g n := by
  unfold restrictH
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem cmp₃ (n : ℕ) :
    δ R U F n ≫ (compare R (off U) (injectiveResolution F) (n+1)).hom =
    (comparison R (injectiveResolution F) U n).hom ≫ (exact_on_injectives R U F).δ n (n+1) rfl := by
  simp [δ]

theorem proposition_3_71 :
    Mono (forgetSupport R F (off U) 0) ∧ ∀ n : ℕ,
      ExactPair (forgetSupport R F (off U) n) (restrictH R F (le_top : U ≤ ⊤) n) ∧
      ExactPair (restrictH R F (le_top : U ≤ ⊤) n) (δ R U F n) ∧
      ExactPair (δ R U F n) (forgetSupport R F (off U) (n+1)) := by
  have h := exact_on_injectives R U F
  let I := injectiveResolution F
  constructor
  · have hm : Mono ((sequence R U F).f.f 0) :=
      ((shortExact_iff_degreewise_shortExact _).mp h 0).mono_f
    have hi := mono_homologyMap_of_mono_of_not_rel (sequence R U F).f 0 (by simp)
    have hc : Mono (forgetSupport R F (off U) 0 ≫ (comparison R I ⊤ 0).hom) := by
      rw [cmp₁]
      infer_instance
    exact mono_of_mono _ (comparison R I ⊤ 0).hom
  intro n
  exact ⟨ExactPair.transport ⟨_,h.homology_exact₂ n⟩ (compare R (off U) I n)
      (comparison R I ⊤ n) (comparison R I U n) (cmp₁ R U F n) (cmp₂ R U F n),
    ExactPair.transport ⟨_,h.homology_exact₃ n (n+1) rfl⟩ (comparison R I ⊤ n)
      (comparison R I U n) (compare R (off U) I (n+1)) (cmp₂ R U F n) (cmp₃ R U F n),
    ExactPair.transport ⟨_,h.homology_exact₁ n (n+1) rfl⟩ (comparison R I U n)
      (compare R (off U) I (n+1)) (comparison R I ⊤ (n+1)) (cmp₃ R U F n)
      (cmp₁ R U F (n+1))⟩

end LocalSequence

end SheafModules

end ANNS.ChapterII
