module

public import ANNS.ChapterIII.HomologyOfGoodCover

/-! # Finite generation of images through part of an exact sequence -/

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

variable {A B C D L : ModuleCat.{0} ℤ}

def FiniteImage (f : A ⟶ B) : Prop := f.hom.range.FG

theorem FiniteImage.of_source (f : A ⟶ B) [Module.Finite ℤ A] : FiniteImage f :=
  Submodule.fg_range _

theorem FiniteImage.pre (f : A ⟶ B) {g : B ⟶ C} (h : FiniteImage g) :
    FiniteImage (f ≫ g) := h.of_le (LinearMap.range_comp_le_range f.hom g.hom)

theorem FiniteImage.post {f : A ⟶ B} (h : FiniteImage f) (g : B ⟶ C) :
    FiniteImage (f ≫ g) := by
  unfold FiniteImage
  rw [ModuleCat.hom_comp,LinearMap.range_comp]
  exact h.map _

theorem FiniteImage.of_epi {f : A ⟶ B} [Epi f] {g : B ⟶ C} (h : FiniteImage (f ≫ g)) :
    FiniteImage g := by
  apply Submodule.FG.of_le h
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
  exact ⟨x,rfl⟩

theorem FiniteImage.total {f : A ⟶ B} [Epi f] (h : FiniteImage f) :
    Module.Finite ℤ B := by
  refine ⟨?_⟩
  rwa [← LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective f).mp inferInstance)]

/-- If A → B → D has finite image and so does the map from ker(B → D)
to C, then A → B → C has finite image. Use the graph of B → D × C. -/
theorem FiniteImage.bridge {f : A ⟶ B} {g : B ⟶ C} {p : B ⟶ D} {s : L ⟶ B}
    (h : s.hom.range = p.hom.ker) (hp : FiniteImage (f ≫ p))
    (hs : FiniteImage (s ≫ g)) : FiniteImage (f ≫ g) := by
  let : Module ℤ (D × C) := Prod.instModule
  let k := (f ≫ p).hom.prod (f ≫ g).hom
  have hk : k.range.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst ℤ D C)
    · apply Submodule.FG.of_le hp
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    apply Submodule.FG.of_le (hs.map (LinearMap.inr ℤ D C))
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hw : p.hom (f.hom x) = 0 := hx
    have ha : f.hom x ∈ s.hom.range := by rw [h];exact hw
    obtain ⟨y,hy⟩ := ha
    refine ⟨_,⟨y,rfl⟩,Prod.ext ?_ ?_⟩
    · exact hw.symm
    exact congrArg g.hom hy
  apply Submodule.FG.of_le (hk.map (LinearMap.snd ℤ D C))
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,rfl⟩

end ANNS.ChapterIII.FiniteHomology
