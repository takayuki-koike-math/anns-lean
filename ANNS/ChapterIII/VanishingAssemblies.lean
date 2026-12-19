module

public import ANNS.ChapterIII.PureKodairaVanishing
public import Oka.ClosedSupportCohomology
public import ANNS.ChapterIII.AtlasMorphism

/-! # ANNS III.2.119. Vanishing passes to direct images under finite closed maps and finite direct sums -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Kodaira

open Atlas HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.ChapterII.Ringed
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000


attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

theorem vanishing_sum {ι : Type} [Fintype ι] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
    (M : ι → SheafOfModules.{0} R) (h : ∀ i, Cartan.PositiveVanishing (M i)) :
    Cartan.PositiveVanishing (⨁ M) := by
  intro q hq
  apply (Cartan.vanishing_iff _ _).mpr
  let F := SheafOfModules.toSheaf.{0} R ⋙ Sheaf.functorH.{0} _ q
  have he (i : ι) : IsZero (F.obj (M i)) := by
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    exact (Cartan.vanishing_iff _ _).mp (h i q hq)
  apply (AddCommGrpCat.isZero_iff_subsingleton (G := F.obj (⨁ M))).mp
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id,← biproduct.total,F.map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [F.map_comp,(he i).eq_of_tgt (F.map (biproduct.π M i)) 0,zero_comp]

theorem vanishing_direct [T2Space X] {A : Atlas X} {B : Atlas Y} {f : X → Y}
    (hf : A.Regular B f) (hc : Topology.IsClosedEmbedding f)
    (M : Modules.Mod A.object.space.toRingedSpace) (h : Cartan.PositiveVanishing M) :
    Cartan.PositiveVanishing ((Modules.direct (morphism hf).val.toShHom).obj M) := by
  let j := TopCat.ofHom (show C(X,Y) from ⟨f,hf.continuous⟩)
  intro q hq
  apply (Cartan.vanishing_iff _ _).mpr
  have := (Cartan.vanishing_iff M q).mp (h q hq)
  exact (Oka.Grauert.FiniteComparison.cohomology
    (Oka.Grauert.ClosedSupport.finite (f := j) hc)
      ((SheafOfModules.toSheaf _).obj M) q).surjective.subsingleton

end Kodaira

end ANNS.ChapterIII.ComplexGeometry
