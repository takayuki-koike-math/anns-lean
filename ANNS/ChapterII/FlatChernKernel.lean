module

public import ANNS.ChapterII.ContinuousAtlasFlat

/-! # ANNS II.3.86–88. Exactly the integral classes killed by the change to locally constant complex coefficients arise from flat lines. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}


private theorem zero_of_exact {S : ShortComplex AddCommGrpCat.{0}} (_ : S.Exact) (y : S.X₁) :
    S.g (S.f y) = 0 := ConcreteCategory.congr_hom S.zero y

omit [T2Space X] [ParacompactSpace X] in
theorem connecting_composite (y : Hs (GX X UnitGroup) 1) :
    Sheaf.H.map (localExp X).f 2 (connectingS (localExp_exact X) 1 y) = 0 := by
  exact zero_of_exact (Sheaf.H.longSequence_exact₁'.{0} (localExp_exact X) 1 2 rfl) y

theorem flat_killed (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 := by
  rw [flat_chern c hc]
  exact connecting_composite _

theorem flat_range (x : Hs (GX X ℤ) 2) :
    (∃ (J : Type) (d : Cocycle J X ℂˣ), d.IsFlat ∧ chern d = x) ↔
      Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 x = 0 := by
  constructor
  · rintro ⟨J,d,hd,rfl⟩
    exact flat_killed d hd
  · intro hx
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (localExp_exact X) x hx (show 1+1 = 2 from rfl)
    obtain ⟨z,hz⟩ := (global_bijective (GX X UnitGroup) 1).2 y
    obtain ⟨J,d,hd,he⟩ := Transition.FlatClass.cech_surjective (G := ℂˣ) z
    refine ⟨J,d,hd,?_⟩
    rw [flat_chern d hd,he]
    exact (congrArg (connectingS (localExp_exact X) 1) hz).trans hy

theorem flat_product_of_injective
    (h : Function.Injective (Sheaf.H.map.{0} (coefficient X (fromInteger ℂ 1)) 2))
    (P : CousinData.Flat.Presented X ℂˣ ℂ) :
    P.space.atlas.Isomorphic (Transition.productAtlas X) := by
  apply (chern_zero_iff_product P.space).mp
  exact h ((flat_killed _ P.flat).trans (map_zero _).symm)

end ANNS.ChapterII.ContinuousAtlas
