module

public import ANNS.ChapterII.CompactMVDifference

/-! # ANNS II.3.74. The sequence on flabby complexes -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
variable [LocallyCompactSpace X] (K : CochainComplex (SheafOfModules.{u} R) ℕ)
    (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i))

abbrev H (U : Opens X) (n : ℕ) := (onOpen R K U).homology n

def pair (U V : Opens X) (n : ℕ) : H R K (U ⊓ V) n ⟶ H R K U n ⊞ H R K V n :=
  biprod.lift (homologyMap (extendComplex R K inf_le_left) n)
    (homologyMap (extendComplex R K inf_le_right) n)

def difference (U V : Opens X) (n : ℕ) : H R K U n ⊞ H R K V n ⟶ H R K ⊤ n :=
  biprod.desc (homologyMap (extendComplex R K le_top) n)
    (-(homologyMap (extendComplex R K le_top) n))

def connecting (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i)) (n : ℕ) :
    H R K ⊤ n ⟶ H R K (U ⊓ V) (n+1) :=
  (mv_shortExact R K h hf).δ n (n+1) rfl

def sumIso (U V : Opens X) (n : ℕ) :
    (mv R K U V).X₂.homology n ≅ H R K U n ⊞ H R K V n :=
  (homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).mapBiprod (onOpen R K U) (onOpen R K V)

omit [LocallyCompactSpace X] in
theorem pair_eq (U V : Opens X) (n : ℕ) :
    homologyMap (mv R K U V).f n ≫ (sumIso R K U V n).hom = pair R K U V n :=
  biprod.map_lift_mapBiprod (homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n)
    (onOpen R K U) (onOpen R K V) (extendComplex R K inf_le_left) (extendComplex R K inf_le_right)

omit [LocallyCompactSpace X] in
theorem difference_eq (U V : Opens X) (n : ℕ) :
    (sumIso R K U V n).hom ≫ difference R K U V n = homologyMap (mv R K U V).g n := by
  unfold difference
  rw [← homologyMap_neg]
  exact biprod.mapBiprod_hom_desc (homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n)
    (onOpen R K U) (onOpen R K V) (extendComplex R K le_top)
      (-(extendComplex R K le_top))

include hf h in
theorem pair_mono : Mono (pair R K U V 0) := by
  have hm : Mono ((mv R K U V).f.f 0) :=
    ((shortExact_iff_degreewise_shortExact _).mp (mv_shortExact R K h hf) 0).mono_f
  have h₁ := mono_homologyMap_of_mono_of_not_rel (mv R K U V).f 0 (by simp)
  rw [← pair_eq]
  infer_instance

omit [LocallyCompactSpace X] in
theorem inverse_pair (U V : Opens X) (n : ℕ) :
    pair R K U V n ≫ (sumIso R K U V n).inv = homologyMap (mv R K U V).f n := by
  rw [← pair_eq,Category.assoc,Iso.hom_inv_id,Category.comp_id]

omit [LocallyCompactSpace X] in
theorem inverse_difference (U V : Opens X) (n : ℕ) :
    (sumIso R K U V n).inv ≫ homologyMap (mv R K U V).g n = difference R K U V n := by
  rw [← difference_eq,Iso.inv_hom_id_assoc]

theorem exact_sequence (n : ℕ) :
    ExactPair (pair R K U V n) (difference R K U V n) ∧
    ExactPair (difference R K U V n) (connecting R K h hf n) ∧
    ExactPair (connecting R K h hf n) (pair R K U V (n+1)) := by
  have e := mv_shortExact R K h hf
  have p (i : ℕ) := (inverse_pair R K U V i).trans (Category.id_comp _).symm
  have d := (Category.comp_id (difference R K U V n)).trans (inverse_difference R K U V n).symm
  have c := (Category.comp_id (connecting R K h hf n)).trans (Category.id_comp _).symm
  exact ⟨ExactPair.transport ⟨_,e.homology_exact₂ n⟩ (Iso.refl _) (sumIso R K U V n).symm
      (Iso.refl _) (p n) d,
    ExactPair.transport ⟨_,e.homology_exact₃ n (n+1) rfl⟩ (sumIso R K U V n).symm
      (Iso.refl _) (Iso.refl _) d c,
    ExactPair.transport ⟨_,e.homology_exact₁ n (n+1) rfl⟩ (Iso.refl _)
      (Iso.refl _) (sumIso R K U V (n+1)).symm c (p (n+1))⟩

end CompactMV

end SheafModules

end ANNS.ChapterII
