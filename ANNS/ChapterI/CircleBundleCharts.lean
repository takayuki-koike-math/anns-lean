module

public import ANNS.ChapterI.CircleStandardCoordinates
public import ANNS.ChapterI.OpenCompactCover
public import ANNS.ChapterI.SmoothBundleSections
public import ANNS.ChapterI.SquareSmoothPartitions
public import Mathlib.Topology.VectorBundle.Constructions

/-! # Actual finite bundle charts for the circle Sobolev model

The angle charts are restrictions of the additive covering charts. Their
coordinate images lie strictly inside one period. A finite smooth square
partition and the ordinary bundle-coordinate data are constructed from them.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle IsManifold
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard

variable (T : ℝ) [Fact (0 < T)]

def angleWindow (x : AddCircle T) : Set (Fin 1 → ℝ) :=
  coordinate ⁻¹' Ioo (coordinate ((covering T).representative x)-T/4)
    (coordinate ((covering T).representative x)+T/4)

theorem angleWindow_open (x : AddCircle T) : IsOpen (angleWindow T x) :=
  isOpen_Ioo.preimage coordinate.continuous

def smallSource (x : AddCircle T) : Set (AddCircle T) :=
  ((covering T).chart x).source ∩ (covering T).chart x ⁻¹' angleWindow T x

theorem smallSource_open (x : AddCircle T) : IsOpen (smallSource T x) :=
  ((covering T).chart x).isOpen_inter_preimage (angleWindow_open T x)

def smallChart (x : AddCircle T) : OpenPartialHomeomorph (AddCircle T) (Fin 1 → ℝ) :=
  ((covering T).chart x).restr (smallSource T x)

theorem chart_representative (x : AddCircle T) :
    (covering T).chart x x=(covering T).representative x := by
  have h := ((covering T).liftChart ((covering T).representative x)).right_inv
    ((covering T).local_homeomorph.self_mem_localInverseAt_target)
  rw [(covering T).liftChart_symm,(covering T).projection_representative] at h
  exact h

theorem smallChart_source (x : AddCircle T) : x ∈ (smallChart T x).source := by
  rw [smallChart,OpenPartialHomeomorph.restr_source' _ _ (smallSource_open T x)]
  refine ⟨(covering T).mem_chart_source x,(covering T).mem_chart_source x,?_⟩
  change coordinate ((covering T).chart x x) ∈ Ioo _ _
  rw [chart_representative]
  have hT := Fact.out (p := 0<T)
  constructor <;> linarith

theorem smallChart_symm (x : AddCircle T) :
    ⇑(smallChart T x).symm=⇑(covering T).projection :=
  (covering T).liftChart_symm _

theorem smallChart_smooth (x : AddCircle T) :
    smallChart T x ∈ maximalAtlas 𝓘(ℝ,Fin 1 → ℝ) ∞ (AddCircle T) :=
  restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ,Fin 1 → ℝ))
    ((covering T).liftChart_mem_maximalAtlas _) (smallSource_open T x)

theorem smallChart_target_window (x : AddCircle T) :
    (smallChart T x).target ⊆ angleWindow T x := by
  intro y hy
  have h := (smallChart T x).map_target hy
  rw [smallChart,OpenPartialHomeomorph.restr_source' _ _ (smallSource_open T x)] at h
  have hw := h.2.2
  change (covering T).chart x ((smallChart T x).symm y) ∈ angleWindow T x at hw
  change (smallChart T x) ((smallChart T x).symm y) ∈ angleWindow T x at hw
  rwa [(smallChart T x).right_inv hy] at hw

def periodStart (x : AddCircle T) : ℝ := coordinate ((covering T).representative x)-T/2

theorem smallChart_target_period (x : AddCircle T) {y : Fin 1 → ℝ}
    (hy : y ∈ (smallChart T x).target) :
    coordinate y ∈ Ioc (periodStart T x) (periodStart T x+T) := by
  have hw := smallChart_target_window T x hy
  change coordinate y ∈ Ioo _ _ at hw
  have hT := Fact.out (p := 0<T)
  dsimp [periodStart]
  constructor <;> linarith [hw.1,hw.2]

def anglePartition : SquareSmoothPartition (E := Fin 1 → ℝ)
    (fun x : AddCircle T ↦ (smallChart T x).source) :=
  Classical.choice (SquareSmoothPartition.exists_of_open_cover _
    (fun x ↦ (smallChart T x).open_source) (fun x ↦ ⟨x,smallChart_source T x⟩))

abbrev LineBundle := Bundle.Trivial (AddCircle T) (Fin 1 → ℂ)

def bundleCover : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle T) where
  Index := (anglePartition T).Index
  countable := inferInstance
  chart i := smallChart T ((anglePartition T).chart i)
  chart_smooth i := smallChart_smooth T _
  trivialization _ := Bundle.Trivial.trivialization (AddCircle T) (Fin 1 → ℂ)
  trivialization_mem _ := ⟨by exact Set.mem_singleton _⟩
  source_subset _ := by simp
  covers x := by
    by_contra h
    have hz : ∀ i : (anglePartition T).Index,(anglePartition T).weight i x=0 := by
      intro i
      apply image_eq_zero_of_notMem_tsupport
      intro hi
      exact h ⟨i,(anglePartition T).subordinate i hi⟩
    have he := (anglePartition T).sum_sq x
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at he
    exact zero_ne_one he
  compact i := SmoothFunctions.openCompactCover (smallChart T _).open_target
  compact_locally i := SmoothFunctions.openCompactCover_locally (smallChart T _).open_target

instance : Fintype (bundleCover T).Index := (anglePartition T).finite

def bundlePartition : SquareSmoothPartition (E := Fin 1 → ℝ)
    (fun i : (bundleCover T).Index ↦ ((bundleCover T).chart i).source) where
  Index := (anglePartition T).Index
  finite := inferInstance
  chart i := i
  weight := (anglePartition T).weight
  nonneg := (anglePartition T).nonneg
  compact := (anglePartition T).compact
  subordinate := (anglePartition T).subordinate
  sum_sq := (anglePartition T).sum_sq

end ANNS.CircleStandard
