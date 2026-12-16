module

public import ANNS.ChapterII.FlatTransportCompare
public import ANNS.ChapterII.LocalDRGlobalCech

/-! # ANNS II.3.65, II.3.73, II.3.83. The actual map on parallel sections and the comparison with Ext. -/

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

open OrderedCech
attribute [local instance] OrderedCech.has_ext

def parallel :
    Parallel.sheaf c hc A ≅ Parallel.sheaf d hd D :=
  (parallelIso c hc A).symm ≪≫
    (Underlying.forgetAb (Coeff M)).mapIso (coefficientIso P hc hd A D) ≪≫ parallelIso d hd D

theorem parallel_sections (U : Opens M) (z : Parallel.sectionGroup c hc A U) :
    ((parallel P hc hd A D).hom.hom.app (op U) z).val =
      linear P hc hd A D U 0 z.val := by
  obtain ⟨s,rfl⟩ := (parallelSections c hc A U).surjective z
  change (parallelSections d hd D U ((coefficient P hc hd A D).val.app (op U)
    ((parallelSections c hc A U).symm (parallelSections c hc A U s)))).val = _
  rw [AddEquiv.symm_apply_apply]
  exact coefficient_value P hc hd A D s

theorem parallel_square :
    (parallelIso c hc A).hom ≫ (parallel P hc hd A D).hom =
      (Underlying.forgetAb (Coeff M)).map (coefficient P hc hd A D) ≫
        (parallelIso d hd D).hom := by
  simp only [parallel,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  rfl

theorem parallel_cohomology (q : ℕ) (z : (H M q).obj (flatSheaf c hc A)) :
    Sheaf.H.map (parallel P hc hd A D).hom q (parallelCohomology c hc A q z) =
      parallelCohomology d hd D q ((H M q).map (coefficient P hc hd A D) z) := by
  let f := coefficient P hc hd A D
  let T := Sheaf.functorH.{0} (Opens.grothendieckTopology M) q
  change Sheaf.H.map _ q (Underlying.via _ (parallelIso c hc A) q z) =
    Underlying.via _ (parallelIso d hd D) q ((Underlying.D (Coeff M) q).map f z)
  rw [Underlying.via_apply,Underlying.via_apply,Underlying.compare_natural]
  exact ConcreteCategory.congr_hom
    ((T.map_comp _ _).symm.trans ((congrArg (fun i ↦ T.map i)
      (parallel_square P hc hd A D)).trans (T.map_comp _ _))) _

end ANNS.ChapterII.LocalDeRham.Change
