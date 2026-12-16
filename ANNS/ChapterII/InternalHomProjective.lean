module

public import ANNS.ChapterII.InternalHomLifts
public import ANNS.ChapterII.SplittingSheaf
public import ANNS.ChapterII.RingedExamples

/-! # ANNS II.3.103, II.3.108. Eliminate both Hom-sheaf hypotheses from the H¹ lifting argument. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules
open SheafModules FunctionRegularity
variable {S : TopCat.{0}} (B : Functions S)

abbrev space := B.lrs.toRingedSpace
variable {M N P : Modules.Mod (space B)} [T2Space S] [ParacompactSpace S]
    (hp : B.toFunctionRegularity.Partitions)

include hp in
theorem global_lift (h : IsFramed M) (q : N ⟶ P) [Epi q] (f : M ⟶ P) :
    ∃ s : M ⟶ N, s ≫ q = f := by
  have := post_epi h q
  obtain ⟨a,ha⟩ := Splitting.global_epi hp (post M q) (globals M P f)
  refine ⟨(globals M N).symm a,(globals M P).injective ?_⟩
  rw [globals_post,Equiv.apply_symm_apply]
  exact ha

include hp in
theorem projective (h : FiniteLocallyFree M) : Projective M where
  factors f q _ := global_lift B hp (framed h) q f

include hp in
/-- The identity lifts because H¹ of the kernel of postcomposition vanishes. -/
theorem proposition_3_108_sheaf (h : FiniteLocallyFree M) (q : N ⟶ M) [Epi q] :
    ∃ s : M ⟶ N, s ≫ q = 𝟙 M :=
  global_lift B hp (framed h) q (𝟙 M)

theorem continuous_projective {M : Modules.Mod (space (Functions.continuous S))}
    (h : FiniteLocallyFree M) : Projective M :=
  projective _ (continuous_partitions S) h

open scoped ContDiff Manifold
omit [ParacompactSpace S] in
theorem smooth_projective (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E S] [IsManifold 𝓘(ℝ,E) ∞ S]
    [SigmaCompactSpace S] {M : Modules.Mod (space (Functions.smooth 𝓘(ℝ,E) S))}
    (h : FiniteLocallyFree M) : Projective M := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace E S
  exact projective _ (smooth_partitions 𝓘(ℝ,E) S) h

end ANNS.ChapterII.Ringed.InternalHom
