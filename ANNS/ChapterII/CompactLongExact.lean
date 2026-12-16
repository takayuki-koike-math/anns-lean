module

public import ANNS.ChapterII.CompactSystemComparison

/-! # ANNS II.3.72. The compactly supported long exact sequence -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactSequence

open MayerVietoris HomologicalComplex

variable [T2Space X]

variable (F : SheafOfModules.{u} R)

abbrev sequence := seq R (injectiveResolution F).cocomplex

theorem exact_on_injectives : (sequence R F).ShortExact :=
  seq_exact R _ (resolution_flabby R _)

def δ (n : ℕ) :
    limitGroup R F n ⟶ (LocalSequence.supportGroups R (Supports.compact X) (n+1)).obj F :=
  (comparisonEnd R F n).hom ≫
    (exact_on_injectives R F).δ n (n+1) rfl ≫
      (LocalSequence.compare R (Supports.compact X) (injectiveResolution F) (n+1)).inv

theorem cmp₁ (n : ℕ) :
    LocalSequence.forgetSupport R F (Supports.compact X) n ≫ (comparison R (injectiveResolution F) ⊤ n).hom =
    (LocalSequence.compare R (Supports.compact X) (injectiveResolution F) n).hom ≫ homologyMap (sequence R F).f n := by
  unfold LocalSequence.forgetSupport
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem cmp₂ (n : ℕ) :
    restrictionAtInfinity R F n ≫ (comparisonEnd R F n).hom =
    (comparison R (injectiveResolution F) ⊤ n).hom ≫ homologyMap (sequence R F).g n := by
  unfold restrictionAtInfinity
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem cmp₃ (n : ℕ) :
    δ R F n ≫ (LocalSequence.compare R (Supports.compact X) (injectiveResolution F) (n+1)).hom =
    (comparisonEnd R F n).hom ≫ (exact_on_injectives R F).δ n (n+1) rfl := by
  simp [δ]

theorem proposition_3_72 :
    Mono (LocalSequence.forgetSupport R F (Supports.compact X) 0) ∧ ∀ n : ℕ,
      ExactPair (LocalSequence.forgetSupport R F (Supports.compact X) n) (restrictionAtInfinity R F n) ∧
      ExactPair (restrictionAtInfinity R F n) (δ R F n) ∧
      ExactPair (δ R F n) (LocalSequence.forgetSupport R F (Supports.compact X) (n+1)) := by
  have h := exact_on_injectives R F
  let I := injectiveResolution F
  constructor
  · have hm : Mono ((sequence R F).f.f 0) :=
      ((shortExact_iff_degreewise_shortExact _).mp h 0).mono_f
    have hi := mono_homologyMap_of_mono_of_not_rel (sequence R F).f 0 (by simp)
    have hc : Mono (LocalSequence.forgetSupport R F (Supports.compact X) 0 ≫ (comparison R I ⊤ 0).hom) := by
      rw [cmp₁]
      infer_instance
    exact mono_of_mono _ (comparison R I ⊤ 0).hom
  intro n
  exact ⟨ExactPair.transport ⟨_,h.homology_exact₂ n⟩ (LocalSequence.compare R (Supports.compact X) I n)
      (comparison R I ⊤ n) (comparisonEnd R F n) (cmp₁ R F n) (cmp₂ R F n),
    ExactPair.transport ⟨_,h.homology_exact₃ n (n+1) rfl⟩ (comparison R I ⊤ n)
      (comparisonEnd R F n) (LocalSequence.compare R (Supports.compact X) I (n+1)) (cmp₂ R F n) (cmp₃ R F n),
    ExactPair.transport ⟨_,h.homology_exact₁ n (n+1) rfl⟩ (comparisonEnd R F n)
      (LocalSequence.compare R (Supports.compact X) I (n+1)) (comparison R I ⊤ (n+1)) (cmp₃ R F n)
      (cmp₁ R F (n+1))⟩

end CompactSequence

end SheafModules

end ANNS.ChapterII
