module

public import Oka.HyperShift
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-! The two halves of a truncation triangle in the bounded-below category, in the degrees they retain. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {M : DerivedCategory.Plus C}

abbrev coh (M : DerivedCategory.Plus C) (n : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor C n).obj M

abbrev cut (M : DerivedCategory.Plus C) (a : ℤ) :=
  (DerivedCategory.Plus.TStructure.t.triangleLEGT a).obj M

theorem distinguished (M : DerivedCategory.Plus C) (a : ℤ) :
    cut M a ∈ distTriang _ :=
  DerivedCategory.Plus.TStructure.t.triangleLEGT_distinguished a M

variable (M : DerivedCategory.Plus C) (a : ℤ)

theorem cut_le : (cut M a).obj₁.IsLE a :=
  DerivedCategory.Plus.TStructure.t.isLE_truncLE_obj M a a le_rfl

theorem cut_ge : (cut M a).obj₃.IsGE (a+1) :=
  DerivedCategory.Plus.TStructure.t.isGE_truncGT_obj M a (a+1) le_rfl

theorem cut_left (i : ℤ) (e : i ≤ a) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C i).map (cut M a).mor₁) := by
  let H := DerivedCategory.Plus.homologyFunctor C 0
  let _ := cut_ge M a
  have u : Mono ((H.shift i).map (cut M a).mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff _ (distinguished M a) (i-1) i
      (by omega)).mpr (DerivedCategory.Plus.isZero_homology_of_isGE
        (cut M a).obj₃ (a+1) (i-1) (by omega) |>.eq_of_src _ _)
  have v : Epi ((H.shift i).map (cut M a).mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff _ (distinguished M a) i).mpr
      ((cut M a).obj₃.isZero_homology_of_isGE (a+1) i (by omega) |>.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H.shift i).map (cut M a).mor₁)

theorem cut_right (i : ℤ) (e : a < i) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C i).map (cut M a).mor₂) := by
  let H := DerivedCategory.Plus.homologyFunctor C 0
  let _ := cut_le M a
  have u : Mono ((H.shift i).map (cut M a).mor₂) :=
    (H.homologySequence_mono_shift_map_mor₂_iff _ (distinguished M a) i).mpr
      ((cut M a).obj₁.isZero_homology_of_isLE a i e |>.eq_of_src _ _)
  have v : Epi ((H.shift i).map (cut M a).mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff _ (distinguished M a) i (i+1) rfl).mpr
      ((cut M a).obj₁.isZero_homology_of_isLE a (i+1) (by omega) |>.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H.shift i).map (cut M a).mor₂)
end Oka.Grauert.Hyper
