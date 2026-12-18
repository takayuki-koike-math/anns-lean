module

public import Oka.HyperCut

/-! The bottom layer of a bounded-below object is its first possible cohomology, placed in that degree. -/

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

variable (M : DerivedCategory.Plus C) (a : ℤ)

def leftIso (i : ℤ) (e : i ≤ a) : coh (cut M a).obj₁ i ≅ coh M i :=
  let _ := cut_left M a i e
  asIso ((DerivedCategory.Plus.homologyFunctor C i).map (cut M a).mor₁)

def rightIso (i : ℤ) (e : a < i) : coh M i ≅ coh (cut M a).obj₃ i :=
  let _ := cut_right M a i e
  asIso ((DerivedCategory.Plus.homologyFunctor C i).map (cut M a).mor₂)

theorem layer_ge [M.IsGE a] : (cut M a).obj₁.IsGE a :=
  (DerivedCategory.Plus.isGE_ι_obj_iff _ _).mp ((DerivedCategory.isGE_iff _ _).mpr
    (fun i e => (M.isZero_homology_of_isGE a i e).of_iso (leftIso M a i e.le)))

theorem pure [M.IsGE a] [M.IsLE a] :
    Nonempty (M ≅ (DerivedCategory.Plus.singleFunctor C a).obj (coh M a)) := by
  obtain ⟨X,⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj M) a
  let b : coh M a ≅ X := (DerivedCategory.homologyFunctor C a).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C a).app X
  exact ⟨DerivedCategory.Plus.ι.preimageIso
    (e ≪≫ (DerivedCategory.singleFunctor C a).mapIso b.symm)⟩

theorem layer [M.IsGE a] :
    Nonempty ((cut M a).obj₁ ≅ (DerivedCategory.Plus.singleFunctor C a).obj (coh M a)) := by
  let _ := layer_ge M a
  let _ := cut_le M a
  obtain ⟨e⟩ := pure (cut M a).obj₁ a
  exact ⟨e ≪≫ (DerivedCategory.Plus.singleFunctor C a).mapIso (leftIso M a a le_rfl)⟩
end Oka.Grauert.Hyper
