module

public import ANNS.ChapterII.FlatChernPeriods
public import ANNS.ChapterII.FlatChernSmooth
public import ANNS.ChapterII.FlatChernSingular

/-! # ANNS II.3.86–88. Flatness, integral periods, and the precise torsion obstruction omitted by the torsion-free hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}



variable (hX : LocallyContractibleSpace X)
include hX

theorem admits_flat_iff_complex (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      Integral.SimplicialCochains.ordinaryCoefficientMap (simplices X)
        (fromInteger ℂ 1) 2 (singularChern P.atlas.cocycle) = 0 := by
  rw [flat_presentation_iff,singularChern,← SingularEdge.sheafMap_natural,
    ← map_zero (SingularEdge.sheafMap X ℂ 2),(SingularEdge.sheafMap_bijective hX ℂ 2).1.eq_iff]

theorem admits_flat_iff_periods (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      evalSingular X ℤ 2 (singularChern P.atlas.cocycle) = 0 := by
  rw [admits_flat_iff_complex hX,coefficient_zero_iff]

variable [Module.Finite ℤ (IntegralSingularHomology X 1)]

theorem flat_iff_torsion (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      singularChern P.atlas.cocycle ∈ Submodule.torsion ℤ (LineClass.IntegralH2 X) := by
  exact (admits_flat_iff_complex hX P).trans (coefficient_zero_iff_torsion X 2 (by
    rintro i hi
    obtain rfl : i = 1 := by omega
    infer_instance) _)

theorem torsion_range (z : LineClass.IntegralH2 X) :
    (∃ (J : Type) (c : Cocycle J X ℂˣ), c.IsFlat ∧ singularChern c = z) ↔
      z ∈ Submodule.torsion ℤ (LineClass.IntegralH2 X) :=
  (singularChern_range hX z).trans (coefficient_zero_iff_torsion X 2 (by
    rintro i hi
    obtain rfl : i = 1 := by omega
    infer_instance) z)

theorem flat_iff_line_torsion (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      bundleClass P ∈ Submodule.torsion ℤ (LineClass.Lines X) := by
  rw [flat_iff_torsion hX,← example_3_86_lc_apply hX]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply (example_3_86_lc hX).injective
    rw [map_zero]
    exact (map_zsmul _ (n : ℤ) _).trans hn
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    exact (map_zsmul (example_3_86_lc hX) (n : ℤ) _).symm.trans
      ((congrArg (example_3_86_lc hX) hn).trans (map_zero _))

end ANNS.ChapterII.ContinuousAtlas
