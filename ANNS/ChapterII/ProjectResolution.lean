module

public import ANNS.ChapterII.SpliceResolution

/-! # ANNS II.3.47(iii). Projecting a resolution through an exact functor -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {X Y : C} (I : InjectiveResolution X) (h : ∀ n, Injective (P.obj (I.cocomplex.X n)))

def projectResolution : InjectiveResolution (P.obj X) :=
  resolutionOfExact ((P.mapHomologicalComplex _).obj I.cocomplex) (P.map (I.ι.f 0))
    (P.map_mono _) (by
      change P.map _ ≫ P.map _ = 0
      rw [← P.map_comp, I.ι_f_zero_comp_complex_d, P.map_zero])
    (I.exact₀.map P) (fun n ↦ ShortComplex.Exact.map (I.cocomplex_exactAt_succ n) P) h

theorem projectResolution_zero :
    (projectResolution P I h).ι.f 0 = P.map (I.ι.f 0) := by
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem projected_comparison (J : InjectiveResolution Y)
    (k : ∀ n, Injective (P.obj (J.cocomplex.X n))) (f : X ⟶ Y) :
    (projectResolution P I h).ι.f 0 ≫
        ((P.mapHomologicalComplex _).map (InjectiveResolution.desc f J I)).f 0 =
      P.map f ≫ (projectResolution P J k).ι.f 0 := by
  rw [projectResolution_zero, projectResolution_zero]
  exact (P.map_comp _ _).symm.trans ((congrArg P.map
    (InjectiveResolution.desc_commutes_zero f J I)).trans (P.map_comp _ _))

end Horseshoe

end ANNS.ChapterII
