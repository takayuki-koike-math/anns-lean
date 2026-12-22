module

public import ANNSUedaBridge.SynchronizedPrimitives
public import ANNSUedaBridge.DilationPrinciple

/-! # ANNS IV.2.29, IV.3.3. The completed restriction in (284) and its injectivity. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem coefficient_injective :
    Injective (fun x : (completed C).HOne => fun n => coefficient C n x) := by
  intro x y he
  apply sub_eq_zero.mp
  rw [zero_iff_jet_zero (Center.reduced_finiteHZero hr hc)]
  intro n
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun he n)

/-- Definition IV.2.29, equality (284) in degree one. -/
theorem formula_284 : (rhoHat C).ker = Kfor C := by
  apply AddSubgroup.ext
  intro x
  change rhoHat C x = 0 ↔ _
  rw [zero_iff_jet_zero (Center.reduced_finiteHZero hr hc),mem_Kfor]
  exact forall_congr' fun n => by rw [coefficient_rhoHat]

theorem injective_iff_fplb :
    Injective (rhoHat C) ↔ Line.FPLB C := by
  rw [← AddMonoidHom.ker_eq_bot_iff,formula_284 hr hc,Center.fplb_iff hr hc]

end JetSystem

namespace Dilation
open JetSystem
variable [T2Space X] (d : Dilation C)
include d

theorem formal_kernel (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := Families.natural C
    ((rhoHat C).ker : Set (convergent C).HOne) = closure ({0} : Set (convergent C).HOne) := by
  rw [formula_284 hr hc]
  exact d.proposition_3_3 hr hc

/-- IV.3.3 for the map to cohomology of the completed structure sheaf. -/
theorem formal_injectivity (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    @T2Space (convergent C).HOne (Families.natural C) ↔ Injective (rhoHat C) :=
  (d.corollary_6_14 hr hc).symm.trans (injective_iff_fplb hr hc).symm

end Dilation
end
end ANNS.ChapterIV.JetTopology
