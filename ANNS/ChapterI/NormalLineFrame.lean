module

public import ANNS.ChapterI.NormalChartHalves

/-! # I.8.56. A nonvanishing section of the normal line in adapted coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {Y : Set X}

/-- The normal quotient in a flattening chart is the first coordinate.
A frame is given by its real components. To test the transition law at j it suffices
to differentiate on a single line representing the normal vector at j.
Only continuity at the centers and this one directional derivative are needed. -/
structure NormalFrame (Y : Set X) (F : Type*) [NormedAddCommGroup F] where
  chart : Y → OpenPartialHomeomorph X (ℝ × F)
  mem : ∀ i, i.val ∈ (chart i).source
  center : ∀ i, chart i i.val=0
  zero : ∀ i z, z ∈ (chart i).source → (z ∈ Y ↔ (chart i z).1=0)
  normal : Y → Y → ℝ
  nonzero : ∀ i, normal i i ≠ 0
  cont : ∀ i, ContinuousAt (normal i) i
  transition : ∀ i j, j.val ∈ (chart i).source →
    HasDerivAt (fun t : ℝ ↦ (chart i ((chart j).symm (t * normal j j,0))).1) (normal i j) 0

namespace NormalFrame

variable (A : NormalFrame Y F)

def eqn (i : Y) (z : X) := A.normal i i*(A.chart i z).1
def arc (j : Y) (t : ℝ) := (A.chart j).symm (t*A.normal j j,0)

theorem arc_zero (j : Y) : A.arc j 0=j.val := by
  change (A.chart j).symm (0*A.normal j j,0)=j.val
  rw [zero_mul]
  exact (show (A.chart j).symm 0=j.val by rw [← A.center j,(A.chart j).left_inv (A.mem j)])

theorem arc_tendsto (j : Y) : Tendsto (A.arc j) (𝓝 0) (𝓝 j.val) := by
  have h : (0 : ℝ × F) ∈ (A.chart j).target := A.center j ▸ (A.chart j).map_source (A.mem j)
  have he : Tendsto (fun t : ℝ ↦ (t*A.normal j j,(0 : F))) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : ℝ), (0 : F)))
    simpa only [Pi.mul_apply,zero_mul] using
      ((continuous_id'.mul (continuous_const (y := A.normal j j))).prodMk
        (continuous_const (y := (0 : F)))).tendsto 0
  have ha : Tendsto (A.arc j) (𝓝 0) (𝓝 ((A.chart j).symm 0)) :=
    ((A.chart j).continuousAt_symm h).tendsto.comp he
  rwa [← A.center j,(A.chart j).left_inv (A.mem j)] at ha

theorem eqn_zero (i : Y) {z : X} (hz : z ∈ (A.chart i).source) :
    z ∈ Y ↔ A.eqn i z=0 := by
  simp only [eqn,A.zero i z hz,mul_eq_zero,A.nonzero i,false_or]

theorem eqn_continuous (i : Y) : ContinuousOn (A.eqn i) (A.chart i).source :=
  continuousOn_const.mul (A.chart i).continuousOn.fst

theorem crossing (i j : Y) (hj : j.val ∈ (A.chart i).source)
    (hi : 0 < A.normal i i*A.normal i j) (b : Bool) {s : Set X} (hs : s ∈ 𝓝 j.val) :
    ∃ z ∈ s, A.eqn i z ∈ half b ∧ A.eqn j z ∈ half b :=
  common_sign (A.arc j) (A.arc_tendsto j) (A.arc_zero j) ((A.eqn_zero i hj).mp j.property)
    ((A.eqn_zero j (A.mem j)).mp j.property)
    ((A.transition i j hj).const_mul (A.normal i i))
    ((A.transition j j (A.mem j)).const_mul (A.normal j j)) hi
    (mul_self_pos.mpr (A.nonzero j)) b s hs

def label (i : Y) (z : X) := decide (0 < A.eqn i z)

theorem side_iff (i : Y) {z : X} (hz : z ∈ (A.chart i).source) (b : Bool) :
    z ∈ side Y (A.label i) b ↔ A.eqn i z ∈ half b := by
  rw [half_sign]
  exact and_congr_left' (not_congr (A.eqn_zero i hz))

end NormalFrame

end ANNS.Hypersurface
