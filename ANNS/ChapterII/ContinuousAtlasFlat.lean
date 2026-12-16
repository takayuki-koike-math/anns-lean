module

public import ANNS.ChapterII.ContinuousAtlasTensor
public import ANNS.ChapterII.TransitionClass
public import ANNS.ChapterII.ExponentialComparison
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.85–88. Forgetting flat frames, the exponential diagram and triviality

The morphism from locally constant units to continuous units sends the
flat Čech representative to the actual underlying topological bundle.
The exponential diagram therefore detects triviality of this very bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

open ANNS.AlgebraicTopology ANNS.SimplicialStars

theorem forgetFlat (c : Cocycle ι X G) (hc : c.IsFlat) :
    globalCoeff (lcToContinuous X (Additive G)) 1 (Transition.FlatClass.cech c hc) = cech c := by
  unfold Transition.FlatClass.cech cech
  rw [globalCoeff_leg,cl_cm]
  rfl

theorem forgetFlat_sheaf (c : Cocycle ι X G) (hc : c.IsFlat) :
    Sheaf.H.map (lcToContinuous X (Additive G)) 1
        (globalMap (GX X (Additive G)) 1 (Transition.FlatClass.cech c hc)) =
      globalMap (sheaf X G) 1 (cech c) := by
  rw [← global_natural,forgetFlat]

theorem flat_chern [T2Space X] [ParacompactSpace X] (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    chern c = connectingS (Transition.localExp_exact X) 1
      (globalMap (GX X Transition.UnitGroup) 1 (Transition.FlatClass.cech c hc)) := by
  rw [← exp_naturality,forgetFlat_sheaf]
  rfl

theorem cech_product (X : TopCat.{0}) :
    cech (Transition.productAtlas X).cocycle = 0 := by
  let c := (Transition.productAtlas X).cocycle
  have hz : edges c = 0 := by
    funext t
    apply Subtype.ext
    funext x
    rfl
  have he : cl _ (closed c) = 0 := (cl_zero_iff _ _).mpr ⟨0,(map_zero _).trans hz.symm⟩
  exact (congrArg (leg (units X).obj 1 (total c)) he).trans (map_zero _)

theorem cech_zero_iff_product (P : Presentation X ℂˣ ℂ) :
    cech P.atlas.cocycle = 0 ↔ P.atlas.Isomorphic (Transition.productAtlas X) := by
  rw [← cech_product X,cech_eq_iff_gauge,P.atlas.isomorphic_iff]

theorem chern_zero_iff_product [T2Space X] [ParacompactSpace X] (P : Presentation X ℂˣ ℂ) :
    chern P.atlas.cocycle = 0 ↔ P.atlas.Isomorphic (Transition.productAtlas X) :=
  ((example_3_86 X).map_eq_zero_iff).trans (cech_zero_iff_product P)

theorem mini_exercise_3_88_ii_via_diagram [ConnectedSpace X]
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]
    (h : Triangulable X) (P : CousinData.Flat.Presented X ℂˣ ℂ) :
    P.space.atlas.Isomorphic (Transition.productAtlas X) := by
  apply (cech_zero_iff_product P.space).mp
  apply global_degree_one_injective (units X)
  rw [map_zero]
  exact (forgetFlat_sheaf P.space.atlas.cocycle P.flat).symm.trans
    (mini_exercise_3_88_diagram h _)

end ANNS.ChapterII.ContinuousAtlas
