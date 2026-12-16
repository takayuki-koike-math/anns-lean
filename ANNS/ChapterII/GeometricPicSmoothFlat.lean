module

public import ANNS.ChapterII.GeometricPicSmoothChange
public import ANNS.ChapterII.GeometricPicFlat
public import ANNS.ChapterII.FlatChernSmoothPower

/-! # ANNS II.3.104. The flatness criterion for smooth line sheaves, via the actual change of functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open ANNS.AlgebraicTopology CousinData ContinuousAtlas
open Transition OrderedCech.TopologicalComparison
open InternalHom (scalars)
open FramePullback (power)
open scoped ContinuousAtlas

namespace Smooth
open ContinuousAtlas.Smooth
open FramePullback (invertible picMap picMap_apply)
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [IsManifold 𝓘(ℝ,H) ∞ S] {M : Modules.Mod (CM H S)}

def AdmitsFlat (M : Modules.Mod (CM H S)) : Prop :=
  ∃ F : CousinData.Flat.Presented S ℂˣ ℂ,
    Nonempty (M ≅ (atlas (fromFlat H F)).moduleSheaf)

variable [FiniteDimensional ℝ H] [T2Space S] [SigmaCompactSpace S]

theorem flat_iff_continuous (h : Modules.Invertible M) :
    AdmitsFlat M ↔ Continuous.AdmitsFlat ((inverse (inclusion H S)).obj M) := by
  apply exists_congr
  intro F
  rw [← class_eq_iff h (atlas (fromFlat H F)).invertible,
    ← class_eq_iff (invertible (inclusion H S) h) (Continuous.atlas F.space).invertible,
    ← (toContinuous H S).injective.eq_iff]
  change toContinuous H S (lineClass M h) = toContinuous H S (ofData (atlas (fromFlat H F))) ↔ _
  rw [toContinuous_atlas,toContinuous_eq,picMap_apply]
  rfl

theorem flat_iff_complex (h : Modules.Invertible M) :
    AdmitsFlat M ↔ Sheaf.H.map (coefficient S (fromInteger ℂ 1)) 2
      (chern H S (lineClass M h)) = 0 := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  rw [flat_iff_continuous h,Continuous.flat_iff_complex (invertible (inclusion H S) h),
    ← picMap_apply (inclusion H S) h,← toContinuous_eq,chern_toContinuous]

def singular (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (S : TopCat.{0})
    [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S] [FiniteDimensional ℝ H] [T2Space S]
    [SigmaCompactSpace S] : Pic (CM H S) ≃+ LineClass.IntegralH2 S :=
  (smoothLines H S).trans (example_3_87_singular H S)

theorem singular_apply [ParacompactSpace S] (b : Presented H S) :
    singular H S (ofData (atlas b)) = singularChern b.val.atlas.cocycle := by
  rw [singular,AddEquiv.trans_apply,smoothLines_atlas,ContinuousAtlas.Smooth.singular_apply]

variable [Module.Finite ℤ (IntegralSingularHomology S 1)]

theorem flat_iff_torsion (h : Modules.Invertible M) :
    AdmitsFlat M ↔ lineClass M h ∈ Submodule.torsion ℤ (Pic (CM H S)) := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  rw [flat_iff_continuous h,Continuous.flat_iff_torsion (SingularEdge.lc_of_charted H S)
      (invertible (inclusion H S) h),← picMap_apply (inclusion H S) h,
    ← toContinuous_eq,FramePullback.torsion_map]

theorem flat_iff_power (h : Modules.Invertible M) :
    AdmitsFlat M ↔ ∃ n : ℕ, 0 < n ∧ Nonempty (power M n ≅ scalars (CM H S)) :=
  (flat_iff_torsion h).trans (FramePullback.torsion_iff h)

end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
