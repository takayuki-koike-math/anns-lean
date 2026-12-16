module

public import ANNS.ChapterII.FlatTransportCurrents

/-! # ANNS II.3.65, II.3.73, II.3.83. Composition on current cohomology, restriction of functionals and change of exhaustion. -/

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
variable {n : ℕ} [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (K K' : CompactExhaustion M)

theorem forget (q : ℕ) (x : CompactGeometric c hc A q) :
    ordinaryCurrents P hc hd A D O O' K K' q (forgetCurrents c hc A K q x) =
      forgetCurrents d hd D K' q (compactCurrents P hc hd A D O O' K K' q x) := by
  obtain ⟨y,rfl⟩ := (example_3_73_currents c hc A O K q).surjective x
  rw [← forget_currents,ordinary_currents,compact_currents,← forget_currents,
    ← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    (forgetSupport M q).naturality]

theorem exhausted (q : ℕ) (x : Geometric c hc A K q) :
    ordinaryCurrents (identity hc) hc hc A A O O K K' q x =
      changeExhaustion c hc A K K' q x := by
  obtain ⟨y,rfl⟩ := (example_3_65_currents c hc A O K q).surjective x
  rw [ordinary_currents,changeExhaustion_currents,coefficient_identity,
    CategoryTheory.Functor.map_id]
  rfl

variable {R : Type} {e : CousinData.Cocycle R M B} (Q : Along d e id)
    (he : e.IsFlat)
    (F : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (e.NativeFiber (F := Fin r → ℂ) he))
    (O'' : OrientedAtlasIntegral.OrientedCover F.chart) (K'' : CompactExhaustion M)

theorem ordinaryCurrents_comp (q : ℕ) (x : Geometric c hc A K q) :
    ordinaryCurrents Q hd he D F O' O'' K' K'' q
      (ordinaryCurrents P hc hd A D O O' K K' q x) =
    ordinaryCurrents (P.comp Q continuous_id) hc he A F O O'' K K'' q x := by
  obtain ⟨y,rfl⟩ := (formula85 c hc A O K q).surjective x
  rw [ordinary_formula,ordinary_formula,ordinary_formula,ordinaryH_comp]

theorem compactCurrents_comp (q : ℕ) (x : CompactGeometric c hc A q) :
    compactCurrents Q hd he D F O' O'' K' K'' q
      (compactCurrents P hc hd A D O O' K K' q x) =
    compactCurrents (P.comp Q continuous_id) hc he A F O O'' K K'' q x := by
  obtain ⟨y,rfl⟩ := (formula73 c hc A O K q).surjective x
  rw [compact_formula,compact_formula,compact_formula,compactH_comp]

end ANNS.ChapterII.LocalDeRham.Change
