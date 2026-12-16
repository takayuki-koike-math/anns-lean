module

public import ANNS.ChapterII.ContinuousAtlasSmoothTensor
public import ANNS.ChapterII.ContinuousAtlasFlat

/-! # ANNS II.3.86–87. The forgetful square on bundles and derived H¹ -/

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

def lineSheafEquiv (X : TopCat.{0}) : LineClass.Lines X ≃+ Hs (units X) 1 := by
  have := global_degree_one_iso (units X)
  exact (lineAddEquiv X).trans (AddEquiv.ofBijective (globalMap (units X) 1).hom
    ⟨(AddCommGrpCat.mono_iff_injective _).mp inferInstance,
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance⟩)

theorem lineSheafEquiv_apply (P : Presentation X ℂˣ ℂ) :
    lineSheafEquiv X (bundleClass P) =
      kappa (units X) 1 (total P.atlas.cocycle) (cl _ (closed P.atlas.cocycle)) :=
  global_apply _ _ _ _

theorem delta_lineSheafEquiv [T2Space X] [ParacompactSpace X] (L : LineClass.Lines X) :
    deltaExp X 0 (lineSheafEquiv X L) = chernAddEquiv X L := rfl

namespace Smooth
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem example_3_87_commutes (L : Classes E X) :
    lineSheafEquiv X (forgetAddEquiv E X L) =
      SmoothExponentialSequence.example_3_87 E X (smoothAddEquiv E X L) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep L
  change lineSheafEquiv X (forgetAddEquiv E X (smoothBundleClass P)) = _
  rw [forgetAddEquiv_apply]
  exact (smoothClass_forget P.property).symm

theorem smoothChern_eq_iff_isomorphic (P Q : Presented E X) :
    smoothChern E X (smoothBundleClass P) = smoothChern E X (smoothBundleClass Q) ↔
      Isomorphic P Q := by
  rw [(smoothChern E X).injective.eq_iff]
  exact Quotient.eq

def product (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] : Presented E X :=
  ⟨⟨Unit,X × ℂ,Prod.fst,Transition.productAtlas X⟩,fun _ _ ↦ contMDiff_const⟩

theorem smoothChern_zero_iff_product (P : Presented E X) :
    smoothChern E X (smoothBundleClass P) = 0 ↔ Isomorphic P (product E X) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rw [isomorphic_iff]
  change SmoothExponentialSequence.deltaExp E X 0 (smoothClass P.property) = 0 ↔ _
  rw [chern_eq]
  exact chern_zero_iff_product P.val

end Smooth

end ANNS.ChapterII.ContinuousAtlas
