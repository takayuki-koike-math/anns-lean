module

public import ANNS.ChapterI.OpenEuclideanForms
public import ANNS.ChapterI.ZeroFormConstancy

/-! # I.8.45: Poincare lemma for the de Rham quotient of a star-shaped open set

The complex uses actual smooth alternating forms on the open set and
mathlib's exterior derivative. Every closed positive-degree form is the
derivative of the explicit radial integral, so the actual quotient is zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  (U : Opens E) {p : ℕ}

theorem closed_on {η : Space (F := F) U p} (h : d U η=0) :
    EqOn (extDeriv (η : E → _)) 0 U := by
  intro x hx
  rw [← d_apply_mem U η hx,h]
  rfl

def radialPrimitive (hs : StarConvex ℝ 0 (U : Set E))
    (η : Space (F := F) U (p+1)) : Space (F := F) U p :=
  pack U (FormHomotopy.radialPrimitive (η : E → _))
    (FormHomotopy.radialPrimitive_smooth U.isOpen hs (smooth U η))

theorem radialPrimitive_apply (hs : StarConvex ℝ 0 (U : Set E))
    (η : Space (F := F) U (p+1)) {x : E} (hx : x ∈ U) :
    radialPrimitive U hs η x=∫ t in (0 : ℝ)..1,t^p • (η (t • x)).curryLeft x := by
  rw [radialPrimitive,pack_apply_mem U _ _ hx,FormHomotopy.radialPrimitive_eq_integral]

variable [CompleteSpace F]

theorem d_radialPrimitive (hs : StarConvex ℝ 0 (U : Set E))
    (η : Space (F := F) U (p+1)) (hclosed : d U η=0) :
    d U (radialPrimitive U hs η)=η := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx]
  change extDeriv (pack U _ _ : E → _) x=η x
  rw [(pack_eventuallyEq U _ _ hx).extDeriv_eq]
  exact FormHomotopy.radialPrimitive_d U.isOpen hs (smooth U η) (closed_on U hclosed) hx

theorem boundary_range_eq_top (hs : StarConvex ℝ 0 (U : Set E)) :
    (boundary (F := F) (p := p) U).range=⊤ := by
  apply top_unique
  intro η _
  refine ⟨radialPrimitive U hs η.val,?_⟩
  apply Subtype.ext
  exact d_radialPrimitive U hs η.val η.property

theorem positiveCohomology_subsingleton (hs : StarConvex ℝ 0 (U : Set E)) :
    Subsingleton (PositiveCohomology (F := F) U p) := by
  unfold PositiveCohomology
  rw [boundary_range_eq_top U hs]
  infer_instance

end ANNS.OpenEuclideanForms
