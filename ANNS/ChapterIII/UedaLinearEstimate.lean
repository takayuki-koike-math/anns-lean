module

public import ANNS.ChapterIII.UedaRealAction
public import ANNS.ChapterIII.UedaFiniteSampling

/-! # ANNS III.2.204. Uniform control of cohomology coordinates on any fixed cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem constant_scale (U : I → Opens X) (r : ℝ) (z : ArrayOf I) :
    constantEdges U (r • z) = cm U (change X (scale r)) 1 (constantEdges U z) := by
  funext t
  apply Subtype.ext
  funext x
  rfl

theorem constant_add (U : I → Opens X) (z w : ArrayOf I) :
    constantEdges U (z + w) = constantEdges U z + constantEdges U w := rfl

def closedArrays (U : I → Opens X) : Submodule ℝ (ArrayOf I) where
  carrier := {z | Closed (constantEdges U z)}
  zero_mem' := map_zero (d (GX X ℝ) U 1)
  add_mem' {z w} hz hw := by
    change Closed (constantEdges U (z+w))
    unfold Closed
    rw [constant_add,map_add,show d (GX X ℝ) U 1 (constantEdges U z) = 0 from hz,
      show d (GX X ℝ) U 1 (constantEdges U w) = 0 from hw,add_zero]
  smul_mem' r z hz := by
    change Closed (constantEdges U (r • z))
    unfold Closed
    rw [constant_scale,d_cm,show d (GX X ℝ) U 1 (constantEdges U z) = 0 from hz,map_zero]

def evaluateClass (hu : iSup U = ⊤) : closedArrays U →ₗ[ℝ] Class X ℝ where
  toFun z := classOf hu (constantEdges U z.val) z.property
  map_add' z w := add_class hu _ _ z.property w.property
  map_smul' r z := by
    exact (class_smul hu (constantEdges U z.val) z.property r).symm

theorem Samples.bound [Fintype J] {r : OrderedCech.Refinement U V} (s : Samples r)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) (φ : Class X ℝ →ₗ[ℝ] E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Edges U ℝ) (ha : Closed a) (B : ℝ),
      0 ≤ B → Small a B → ‖φ (classOf hu a ha)‖ ≤ K * B := by
  let f := (φ.comp (evaluateClass hv)).toContinuousLinearMap
  refine ⟨‖f‖,norm_nonneg f,?_⟩
  intro a ha B hb h
  obtain ⟨z,e,hz⟩ := s.read hb h
  have hc : Closed (constantEdges V z) := by rw [e]; exact refine_closed r ha
  let w : closedArrays V := ⟨z,hc⟩
  have eq : f w = φ (classOf hu a ha) := by
    change φ (classOf hv (constantEdges V z) hc) = _
    rw [← refine_class r hu hv a ha]
    exact congrArg φ (congrArg (kappa (GX X ℝ) 1 hv) (cl_eq_mk _ _ _ _ e))
  rw [← eq]
  exact (f.le_opNorm w).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg f))

/-- Only the domain of the finite sampling map needs a finite-dimensional norm. -/
theorem coordinates_bound [CompactSpace X] [T2Space X] (D : ComplexGeometry.Atlas X)
    (hu : iSup U = ⊤) (φ : Class X ℝ →ₗ[ℝ] E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Edges U ℝ) (ha : Closed a) (B : ℝ),
      0 ≤ B → Small a B → ‖φ (classOf hu a ha)‖ ≤ K * B := by
  obtain ⟨J,hJ,V,hv,r,s⟩ := finite_sampling D hu
  let := Fintype.ofFinite J
  exact s.bound hu hv φ

end ANNS.ChapterIII.UedaEstimate.Cech
