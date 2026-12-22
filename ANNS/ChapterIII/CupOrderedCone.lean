module

public import ANNS.ChapterIII.CupAcyclicCarrier

/-! # Coning strictly increasing tuples at their least allowed vertex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace OrderedCarrier
open VertexTuples
variable {I : Type} [LinearOrder I]

abbrev vc (u : Fin (q+1) → I) := SimplicialChains.generator (simplicial I) u

def withinSet (U : Set I) (q : ℕ) : Submodule ℤ (Chains I q) :=
  SimplicialChains.supported (simplicial I) q fun s => StrictMono s ∧ ∀ j,s j ∈ U

def prepend (a : I) (q : ℕ) : Chains I q →ₗ[ℤ] Chains I (q+1) :=
  SimplicialChains.lift (simplicial I) q (fun s => if a = s 0 then 0 else vc (Fin.cons a s))

theorem prepend_hit {a : I} {s : Fin (q+1) → I} (ha : a = s 0) :
    prepend a q (vc s) = 0 := by
  rw [prepend,vc,SimplicialChains.lift_generator,ite_eq_left ha]

theorem prepend_miss {a : I} {s : Fin (q+1) → I} (ha : a ≠ s 0) :
    prepend a q (vc s) = vc (Fin.cons a s) := by
  rw [prepend,vc,SimplicialChains.lift_generator,ite_eq_right ha]

theorem mono_cons {a : I} {s : Fin (q+1) → I} (hs : StrictMono s) (ha : a < s 0) :
    StrictMono (Fin.cons a s : Fin (q+2) → I) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only
    [Fin.cons_zero,Fin.cons_succ] <;> first
    | exact (not_lt_of_ge (Fin.zero_le _) h).elim
    | exact ha.trans_le (hs.monotone (Fin.zero_le _))
    | exact hs (Fin.succ_lt_succ_iff.mp h)

theorem prepend_mem {a : I} {U : Set I} (ha : IsLeast U a)
    {z : Chains I q} (hz : z ∈ withinSet U q) :
    prepend a q z ∈ withinSet U (q+1) := by
  refine SimplicialChains.map_supported (simplicial I) q
    (fun s => StrictMono s ∧ ∀ j,s j ∈ U) _ _ ?_ hz
  intro s hs
  by_cases he : a = s 0
  · rw [prepend_hit he]
    exact zero_mem _
  rw [prepend_miss he]
  apply SimplicialChains.generator_supported
  refine ⟨mono_cons hs.1 (lt_of_le_of_ne (ha.2 (hs.2 0)) he),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ha.1
  | succ i => exact hs.2 i

theorem prepend_boundary_gen (a : I) (s : Fin (q+2) → I) (hs : StrictMono s)
    (ha : a ≤ s 0) :
    boundary I (q+1) (prepend a (q+1) (vc s)) =
      vc s - prepend a q (boundary I q (vc s)) := by
  rcases ha.eq_or_lt with rfl|ha
  · rw [prepend_hit rfl, map_zero,eq_comm,sub_eq_zero,VertexTuples.boundary,vc,
      SimplicialChains.boundary_generator,map_sum,Finset.sum_eq_single 0]
    · rw [map_zsmul,Fin.val_zero,pow_zero,one_zsmul]
      change vc s = prepend (s 0) q (vc (Fin.tail s))
      rw [prepend_miss (hs (Fin.succ_pos 0)).ne,Fin.cons_self_tail]
    · intro i _ hi
      rw [map_zsmul,face_apply,prepend_hit]
      · exact zsmul_zero _
      simp [Fin.succAbove,Fin.pos_of_ne_zero hi]
    · simp
  · rw [prepend_miss ha.ne,vc,← cone_generator I a (q+1) s,boundary_cone_generator]
    unfold vc
    congr 1
    rw [VertexTuples.boundary,SimplicialChains.boundary_generator,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,face_apply,cone_generator,
      prepend_miss (s:=s ∘ i.succAbove) (ha.trans_le (hs.monotone (Fin.zero_le (i.succAbove 0)))).ne]

theorem prepend_boundary_zero_gen (a : I) (s : Fin 1 → I) :
    boundary I 0 (prepend a 0 (vc s)) =
      vc s - (LinearMap.toSpanSingleton ℤ _ (point I a)) (augmentation I (vc s)) := by
  by_cases h : a = s 0
  · rw [prepend_hit h,map_zero,vc,augmentation_generator,LinearMap.toSpanSingleton_apply,one_smul]
    have he : s = fun _ => a := funext fun i => (congrArg s (Subsingleton.elim i 0)).trans h.symm
    rw [he]
    exact (sub_self _).symm
  rw [prepend_miss h,vc,← cone_generator I a 0 s,boundary_cone_zero]

end OrderedCarrier

end ANNS.ChapterIII.IntersectionCup
