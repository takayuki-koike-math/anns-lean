module

public import ANNS.ChapterIII.CupOrderedCone

/-! # A chain map with strictly ordered labels -/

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
open VertexTuples SmallCarrier
variable {I : Type} [LinearOrder I]

theorem prepend_boundary {a : I} {U : Set I} (ha : IsLeast U a)
    {z : Chains I (q+1)} (hz : z ∈ withinSet U (q+1)) :
    boundary I (q+1) (prepend a (q+1) z) = z - prepend a q (boundary I q z) := by
  let A := (boundary I (q+1)).comp (prepend a (q+1))
  let B := LinearMap.id - (prepend a q).comp (boundary I q)
  have h : withinSet U (q+1) ≤ (A-B).ker := by
    apply SimplicialChains.supported_le
    intro s hs
    exact sub_eq_zero.mpr (prepend_boundary_gen a s hs.1 (ha.2 (hs.2 0)))
  exact sub_eq_zero.mp (h hz : A z - B z = 0)

theorem prepend_boundary_zero (a : I) (z : Chains I 0) :
    boundary I 0 (prepend a 0 z) = z - (LinearMap.toSpanSingleton ℤ _ (point I a)) (augmentation I z) := by
  let A := (boundary I 0).comp (prepend a 0)
  let B := LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (point I a)).comp (augmentation I)
  have h : A = B := SimplicialChains.linearMap_ext (simplicial I) _ (prepend_boundary_zero_gen a)
  exact DFunLike.congr_fun h z

theorem mono {U V : Set I} (h : U ⊆ V) : withinSet U q ≤ withinSet V q :=
  SimplicialChains.supported_mono _ _ (fun _ hs => ⟨hs.1,fun i => h (hs.2 i)⟩)

abbrev Op (Y : SSet.{0}) (I : Type) (q : ℕ) := Chain Y q →ₗ[ℤ] Chains I q

variable (l : Y _⦋0⦌ → I)

def lab {q : ℕ} (s : Y _⦋q⦌) := Set.range (labels l s)
omit [LinearOrder I] in
theorem face_lab (s : Y _⦋q+1⦌) (i : Fin (q+2)) : lab l (Y.δ i s) ⊆ lab l s := by
  unfold lab
  rw [labels_face]
  exact Set.range_comp_subset_range _ _

theorem has_least (s : Y _⦋q⦌) : ∃ a, IsLeast (lab l s) a :=
  by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (labels l s) Finset.univ_nonempty
    refine ⟨_,⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hi j (Finset.mem_univ _)

def op (q : ℕ) : Op Y I q :=
  match q with
  | 0 => SimplicialChains.lift Y 0 fun s => vc (labels l s)
  | q+1 => SimplicialChains.lift Y (q+1) fun s =>
      prepend (has_least l s).choose q (op q (delta Y q (unitChain Y s)))

theorem op_zero (s : Y _⦋0⦌) :
    op l 0 (unitChain Y s) = vc (labels l s) := by
  rw [op,unitChain,SimplicialChains.lift_generator]

theorem op_succ (s : Y _⦋q+1⦌) :
    op l (q+1) (unitChain Y s) =
      prepend (has_least l s).choose q (op l q (delta Y q (unitChain Y s))) := by
  rw [op,unitChain,SimplicialChains.lift_generator]

theorem op_mem (q : ℕ) (s : Y _⦋q⦌) : op l q (unitChain Y s) ∈ withinSet (lab l s) q := by
  induction q with
  | zero =>
    rw [op_zero]
    apply SimplicialChains.generator_supported
    refine ⟨?_,fun i => ⟨i,rfl⟩⟩
    intro i j h
    exact (h.ne (Subsingleton.elim (α:=Fin 1) i j)).elim
  | succ q ih =>
    rw [op_succ]
    apply prepend_mem (has_least l s).choose_spec
    exact map_boundary _ (op l q) s fun i => mono (face_lab l s i) (ih _)

theorem op_aug (z : Chain Y 0) : augmentation I (op l 0 z) =
    SimplicialChains.lift Y 0 (fun _ => (1 : ℤ)) z := by
  have h : (augmentation I).comp (op l 0) = SimplicialChains.lift Y 0 (fun _ => (1 : ℤ)) := by
    apply SimplicialChains.linearMap_ext
    intro s
    rw [LinearMap.comp_apply,SimplicialChains.lift_generator]
    change augmentation I (op l 0 (unitChain Y s)) = 1
    rw [op_zero,vc,augmentation_generator]
  exact DFunLike.congr_fun h z

theorem op_aug_boundary (z : Chain Y 1) : augmentation I (op l 0 (delta Y 0 z)) = 0 := by
  rw [op_aug]
  have h : (SimplicialChains.lift Y 0 (fun _ => (1 : ℤ))).comp (delta Y 0) = 0 := by
    apply SimplicialChains.linearMap_ext
    intro s
    rw [LinearMap.comp_apply,SmallCarrier.delta,SimplicialChains.boundary_generator,map_sum]
    simp only [map_zsmul,SimplicialChains.lift_generator,LinearMap.zero_apply]
    change ∑ i : Fin 2, (-1 : ℤ)^i.val • (1 : ℤ) = 0
    norm_num [Fin.sum_univ_two]
  exact DFunLike.congr_fun h z

theorem op_boundary (q : ℕ) (z : Chain Y (q+1)) :
    boundary I q (op l (q+1) z) = op l q (delta Y q z) := by
  suffices hh : (boundary I q).comp (op l (q+1)) = (op l q).comp (delta Y q) from
    DFunLike.congr_fun hh z
  clear z
  induction q with
  | zero =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary I 0 (op l 1 (unitChain Y s)) = op l 0 (delta Y 0 (unitChain Y s))
    rw [op_succ,prepend_boundary_zero,op_aug_boundary,map_zero,sub_zero]
  | succ q ih =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary I (q+1) (op l (q+2) (unitChain Y s)) =
      op l (q+1) (delta Y (q+1) (unitChain Y s))
    have hm : op l (q+1) (delta Y (q+1) (unitChain Y s)) ∈ withinSet (lab l s) (q+1) :=
      map_boundary _ _ _ fun i => mono (face_lab l s i) (op_mem l _ _)
    have hd : boundary I q (op l (q+1) (delta Y (q+1) (unitChain Y s))) = 0 :=
      (DFunLike.congr_fun ih _).trans (by
        rw [LinearMap.comp_apply,show delta Y q (delta Y (q+1) (unitChain Y s)) = 0 from
          boundary_cycle _ q rfl,map_zero])
    rw [op_succ,prepend_boundary (has_least l s).choose_spec hm,hd,map_zero,sub_zero]

end OrderedCarrier

end ANNS.ChapterIII.IntersectionCup
