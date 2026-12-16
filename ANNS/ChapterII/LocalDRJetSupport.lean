module

public import ANNS.ChapterII.LocalDRTestMultiply
public import ANNS.ChapterI.SmoothBundleSeminorms

/-! # ANNS II.3.65, II.3.73. A continuous functional on all smooth sections depends on a compact set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

namespace OpenCurrents
open Bundle BundleOpenCurrent

variable {r : ℕ} {F : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F)

open Filter Topology SmoothFunctions


def jets (a : C.SeminormIndex) : Seminorm ℂ C.compatible :=
  (seminorm (C.chart a.1).open_target (C.compact a.1) a.2.2).comp
    (C.coordinateProjection a.1 a.2.1).toLinearMap

theorem jet_topology : WithSeminorms (jets C) := by
  have hp := withSeminorms_pi (fun j : C.Index ↦ withSeminorms_pi
    (fun _i : Fin r ↦ withSeminorms (C.chart j).open_target (C.compact j)))
  exact Topology.IsInducing.subtypeVal.withSeminorms (f := C.compatible.subtype) hp

def piece (a : C.SeminormIndex) : Set X :=
  (C.chart a.1).symm '' (C.compact a.1).sets a.2.2.1

omit [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)] [VectorBundle ℂ (Fin r → ℂ) F] in
theorem piece_compact (a : C.SeminormIndex) : IsCompact (piece C a) :=
  ((C.compact a.1).compact _).image_of_continuousOn
    ((C.chart a.1).continuousOn_symm.mono ((C.compact a.1).subset _))

def VanishesNear (S : Set X) (s : C.compatible) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, C.glue s y = 0

theorem jet_zero (a : C.SeminormIndex) (s : C.compatible)
    (h : VanishesNear C (piece C a) s) : jets C a s = 0 := by
  obtain ⟨j,i,k,m⟩ := a
  let K := C.compact j
  have hj : jetLinearMap (C.chart j).open_target K k m (s.val j i) = 0 := by
    apply ContinuousMap.ext
    intro y
    have ht : y.val ∈ (C.chart j).target := K.subset k y.property
    have hv : ∀ᶠ z in 𝓝 y.val, C.glue s ((C.chart j).symm z) = 0 :=
      ((C.chart j).continuousAt_symm ht).eventually (h _ ⟨y.val,y.property,rfl⟩)
    have he : (s.val j i).val =ᶠ[𝓝 y.val] 0 := by
      filter_upwards [hv,(C.chart j).open_target.mem_nhds ht] with z hz ht'
      have h' := C.coordinate_glue s j ht'
      rw [hz,map_zero] at h'
      exact congrFun h'.symm i
    have e := (he.filter_mono (nhdsWithin_le_nhds (s := (C.chart j).target))).iteratedFDerivWithin_eq
      (𝕜 := ℝ) he.self_of_nhds m
    change iteratedFDerivWithin ℝ m (s.val j i).val (C.chart j).target y.val = 0
    simpa only [iteratedFDerivWithin_zero,Pi.zero_apply] using e
  change ‖jetLinearMap (C.chart j).open_target K k m (s.val j i)‖ = 0
  rw [hj]
  exact map_zero (normSeminorm ℂ C(K.sets k, E [×m]→L[ℝ] ℂ))

theorem functional_support (T : StrongDual ℂ C.compatible) :
    ∃ K : Compacts X, ∀ s : C.compatible, VanishesNear C K s → T s = 0 := by
  let q := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨t,c,_,h⟩ := q.bound_of_continuous (jet_topology C) T.continuous.norm
  refine ⟨⟨⋃ a ∈ t, piece C a,t.finite_toSet.isCompact_biUnion (fun a _ ↦ piece_compact C a)⟩,?_⟩
  intro s hs
  have hz : (t.sup (jets C)) s ≤ 0 := by
    apply Seminorm.finset_sup_apply_le le_rfl
    intro a ha
    exact le_of_eq (jet_zero C a s fun x hx ↦ hs x (Set.mem_iUnion₂.mpr ⟨a,ha,hx⟩))
  apply norm_le_zero_iff.mp
  exact (h s).trans ((mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg hz))

end OpenCurrents

end ANNS.ChapterII.LocalDeRham
