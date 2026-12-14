module

public import ANNS.ChapterI.GreeneOpenCells
public import ANNS.ChapterI.FlatSimplyConnectedGauge

/-! # Connected intersections in a simply connected open cover by two sets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}


/-- The two-set Phragmén–Brouwer argument via locally constant transition functions. -/
theorem intersection [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (hu : IsOpen U) (hv : IsOpen V) (ha : IsPreconnected U) (hb : IsPreconnected V)
    (hs : U ∪ V = univ) : IsPreconnected (U ∩ V) := by
  classical
  let G := Multiplicative ℤ
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨a,b,hab⟩ := exists_pair_ne G
  intro A B hA hB hAB hx hy
  obtain ⟨x,⟨xu,xv⟩,xa⟩ := hx
  obtain ⟨y,⟨yu,yv⟩,yb⟩ := hy
  by_contra hd
  let f : M → G := fun z ↦ if z ∈ A then a else b
  have hn {z} (hz : z ∈ U ∩ V) (hz' : z ∈ B) : z ∉ A :=
    fun h ↦ hd ⟨z,hz,h,hz'⟩
  have hf : ContinuousOn f (U ∩ V) := by
    intro z hz
    rcases hAB hz with h|h
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (((hA.eventually_mem h).filter_mono nhdsWithin_le_nhds).mono
          fun w hw ↦ ite_eq_left hw) (ite_eq_left h)
    · refine (show ContinuousWithinAt (fun _ ↦ b) (U ∩ V) z from continuousWithinAt_const).congr_of_eventuallyEq ?_ (ite_eq_right (hn hz h))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hB.mem_nhds h)] with w hw hw'
      exact ite_eq_right (hn hw hw')
  let W : Bool → Set M := fun i ↦ if i then U else V
  let g : Bool → M → G := fun i z ↦ if i then f z else 1
  let C : CousinData.Cocycle Bool M G := {
    U := W
    isOpen_U := by rintro (_|_) <;> assumption
    cover := by
      intro z
      rcases (show z ∈ U ∪ V by rw [hs]; trivial) with h|h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    transition := fun i j z ↦ g i z * (g j z)⁻¹
    continuousOn_transition := by
      rintro (_|_) (_|_) <;> simp only [W,g,ite_true,Bool.false_eq_true,ite_false,
        mul_inv_cancel,one_mul,inv_one,mul_one]
      · exact continuousOn_const
      · rw [inter_comm]
        exact (continuous_of_discreteTopology (f := (Inv.inv : G → G))).comp_continuousOn hf
      · exact hf
      · exact continuousOn_const
    cocycle := by intros; group
  }
  obtain ⟨s,hl,he⟩ := C.discrete_global_coordinates
  have hc (i) (h : IsPreconnected (C.U i)) (hx : x ∈ C.U i) (hy : y ∈ C.U i) :
      s i x = s i y := by
    let : PreconnectedSpace (C.U i) := isPreconnected_iff_preconnectedSpace.mp h
    exact (hl i).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  have H (z) (hu : z ∈ U) (hv : z ∈ V) : s true z = f z * s false z := by
    simpa only [C,g,ite_true,Bool.false_eq_true,ite_false,inv_one,mul_one] using
      he true false z hu hv
  have eq := hc true ha xu yu
  rw [H x xu xv,H y yu yv,hc false hb xv yv] at eq
  exact hab (by simpa only [f,ite_eq_left xa,ite_eq_right (hn ⟨yu,yv⟩ yb)] using mul_right_cancel eq)

end ANNS.GreeneWu
