module

public import ANNS.ChapterII.ContinuousAtlasSmooth

/-! # ANNS II.3.87. A continuous isomorphism implies a smooth isomorphism

The new change of coordinates is obtained on a common refinement by
lifting the equality of degree-one classes. It need not coincide with
the original continuous isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical ContDiff Manifold

namespace ANNS.ChapterII.ContinuousAtlas.Smooth
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SmoothExponentialSequence
attribute [local instance] has_ext

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι κ τ : Type} {U : ι → Opens X}

variable {E} {c : Cocycle ι X ℂˣ} {e : Cocycle κ X ℂˣ}

theorem smooth_of_equal (hc : SmoothTransitions E c) (he : SmoothTransitions E e)
    (h : smoothClass hc = smoothClass he) : SmoothRelated E c e := by
  let W := common c e
  let hw := common_cover c e
  let r : OrderedCech.Refinement (opens c) W := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
  let s : OrderedCech.Refinement (opens e) W := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
  let F := units E X
  have h' : onH F.obj r 1 (cl _ (smoothClosed hc)) = onH F.obj s 1 (cl _ (smoothClosed he)) := by
    apply degree_one_inj F hw
    rw [kappa_refine r (total c) hw,kappa_refine s (total e) hw]
    exact h
  rw [cl_pull,cl_pull,cl_change] at h'
  obtain ⟨a,ha⟩ := h'
  let t := cm W (forgetUnits E X) 0 a
  have ht : d (ExponentialSequence.units X) W 0 t =
      pull (ExponentialSequence.units X).obj r 1 (edges c) -
      pull (ExponentialSequence.units X).obj s 1 (edges e) := by
    unfold t
    rw [d_cm,ha,map_sub,cm_pull,cm_pull,forget_edges,forget_edges]
  let D : Change c e (ι × κ) := ⟨sets W,fun i ↦ (W i).isOpen,covers hw,r.index,s.index,
    r.le,s.le,vertex t,fun i ↦ extend_continuous (point _ W t i le_rfl)⟩
  have hD : D.Compatible := by
    intro i j x hi hj
    have hx : x ∈ meet W ![i,j] := by
      intro k
      fin_cases k
      · exact hi
      · exact hj
    have H := vertex_delta t ![i,j] ⟨x,hx⟩
    rw [ht] at H
    change c.transition (r.index i) (r.index j) x / e.transition (s.index i) (s.index j) x =
      vertex t j x / vertex t i x at H
    rw [mul_inv_eq_iff_eq_mul,mul_comm (D.ψ _ _),mul_comm (e.transition _ _ _)]
    exact div_eq_div_iff_mul_eq_mul.mp H
  have smooth : SmoothChange E D := by
    intro i
    let z := point F.obj W a i le_rfl
    have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (val ∘ z.val) := z.property
    have eq : (fun x : W i ↦ (vertex t i x.val).val) = val ∘ z.val := by
      funext x
      exact congrArg Units.val (extend_eq (point _ W t i le_rfl) x)
    rw [← eq] at hs
    exact hs
  exact ⟨D.pointCover,D.compatible_pointCover hD,fun i ↦ smooth (D.cover i).choose⟩

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem smoothClass_eq_iff (hc : SmoothTransitions E c) (he : SmoothTransitions E e) :
    smoothClass hc = smoothClass he ↔ GaugeRelated c e := by
  rw [← (forget_bijective E X 0).1.eq_iff,smoothClass_forget,smoothClass_forget,
    global_degree_one_injective (ExponentialSequence.units X) |>.eq_iff,cech_eq_iff_gauge]

theorem example_3_87_iso (hc : SmoothTransitions E c) (he : SmoothTransitions E e) :
    SmoothRelated E c e ↔ GaugeRelated c e := by
  constructor
  · rintro ⟨D,hD,_⟩
    exact ⟨D,hD⟩
  · exact fun h ↦ smooth_of_equal hc he ((smoothClass_eq_iff hc he).mpr h)

theorem smoothClass_eq_iff_smooth (hc : SmoothTransitions E c) (he : SmoothTransitions E e) :
    smoothClass hc = smoothClass he ↔ SmoothRelated E c e :=
  (smoothClass_eq_iff hc he).trans (example_3_87_iso hc he).symm

end ANNS.ChapterII.ContinuousAtlas.Smooth
