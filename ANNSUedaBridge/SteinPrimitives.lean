module

public import ANNSUedaBridge.OpenProjection

/-! # ANNS IV.1.43. The open projection and control of primitives on a fixed admissible pair. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

/-- IV.1.33, for the indicated structure sheaf cocycles. -/
def Admissible (l : n < m) : Prop :=
  (S.panels n).toGerm.ker =
    ((S.panels m).onWhole.comp (S.res l.le).toLinearMap).ker

def Full (l : n < m) : Prop :=
  S.Admissible l ∧ Surjective (S.panels n).toGerm

theorem criterion (l : n < m) : S.Admissible l ↔
    ∀ v ∈ (S.panels n).toGerm.ker,∃ b,(S.panels m).boundary b = S.res l.le v := by
  constructor
  · intro h v hv
    exact ((S.panels m).onWhole_zero _).mp (show v ∈
      ((S.panels m).onWhole.comp (S.res l.le).toLinearMap).ker from h ▸ hv)
  intro h
  apply le_antisymm
  · exact fun v hv => ((S.panels m).onWhole_zero _).mpr (h v hv)
  intro v hv
  rw [LinearMap.mem_ker,← S.res_class l.le v]
  exact (S.panels m).zero_of_whole hv

abbrev projection (l : n < m) :=
  Lifting.proj (E := ↥(S.panels n).cycles) (F := ↥(S.panels m).cycles)
    (G := (S.panels m).Vertices) (S.panels n).toGerm.ker (S.res l.le) (S.panels m).boundary

variable [T2Space X]

theorem open_projection (h : @T2Space (convergent C).HOne (Families.natural C))
    (l : n < m) (ha : S.Admissible l) :
    Lifting.OpenProjection (E := ↥(S.panels n).cycles) (F := ↥(S.panels m).cycles)
    (G := (S.panels m).Vertices) (S.panels n).toGerm.ker (S.res l.le) (S.panels m).boundary :=
  Lifting.of_closed (E := ↥(S.panels n).cycles) (F := ↥(S.panels m).cycles)
    (G := (S.panels m).Vertices) (S.panels n).toGerm.ker (S.res l.le) (S.panels m).boundary
      (S.closed_leg h n) ((S.criterion l).mp ha)

/-- IV.1.35. Control of a primitive in each prescribed zero neighborhood. -/
theorem corollary_1_35 (h : @T2Space (convergent C).HOne (Families.natural C))
    (l : n < m) (ha : S.Admissible l)
    {W : Set (S.panels m).Vertices} (hw : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : (S.panels n).toGerm.ker),∀ z ∈ U,
      ∃ c ∈ W,(S.panels m).boundary c = S.res l.le z.val :=
  Lifting.OpenProjection.small (E := ↥(S.panels n).cycles) (F := ↥(S.panels m).cycles)
    (G := (S.panels m).Vertices) (S.panels n).toGerm.ker (S.res l.le) (S.panels m).boundary (S.open_projection h l ha) hw

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
