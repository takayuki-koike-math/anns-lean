module

public import ANNS.ChapterII.FlatTransportCompare

/-! # ANNS II.3.65, II.3.73, II.3.83. Identity and composition for the natural comparison maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
variable [T2Space M] [SigmaCompactSpace M]

variable {R : Type} {e : CousinData.Cocycle R M B} (Q : Along d e id)
    (he : e.IsFlat)
    (F : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (e.NativeFiber (F := Fin r → ℂ) he))

theorem ordinaryH_identity (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryH (identity hc) hc hc A A q x = x := by
  obtain ⟨y,rfl⟩ := (example_3_65_forms c hc A q).surjective x
  rw [ordinary,coefficient_identity,CategoryTheory.Functor.map_id]
  rfl

theorem ordinaryH_comp (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryH Q hd he D F q (ordinaryH P hc hd A D q x) =
      ordinaryH (P.comp Q continuous_id) hc he A F q x := by
  obtain ⟨y,rfl⟩ := (example_3_65_forms c hc A q).surjective x
  rw [ordinary,ordinary,ordinary,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
    coefficient_comp]

theorem compactH_identity (q : ℕ) (x : CompactDeRham c hc A q) :
    compactH (identity hc) hc hc A A q x = x := by
  obtain ⟨y,rfl⟩ := (example_3_73_forms c hc A q).surjective x
  rw [compact,coefficient_identity,CategoryTheory.Functor.map_id]
  rfl

theorem compactH_comp (q : ℕ) (x : CompactDeRham c hc A q) :
    compactH Q hd he D F q (compactH P hc hd A D q x) =
      compactH (P.comp Q continuous_id) hc he A F q x := by
  obtain ⟨y,rfl⟩ := (example_3_73_forms c hc A q).surjective x
  rw [compact,compact,compact,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
    coefficient_comp]

end ANNS.ChapterII.LocalDeRham.Change
