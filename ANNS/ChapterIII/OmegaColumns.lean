module

public import ANNS.ChapterIII.ExteriorReadChange
public import ANNS.ChapterIII.TensorColumns

/-! # ANNS III.2.17. Column maps on the fibers of the actual valued exterior bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

theorem good_coordinates (p n : ℕ) (u : X → H (n.choose p)) :
    A.Good u x ↔ ∀ d : Bidegree.Alg n →ₗ[ℂ] ℂ,
      A.Good (fun y ↦ d (fromCoordinates n p (u y))) x := by
  constructor
  · intro h d
    exact h.postcomp ((d.comp (fromCoordinates n p)).toContinuousLinearMap.analyticAt _)
  · intro h
    obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.mpr (coordinates_injective n p))
    apply good_pi.mpr
    intro i
    apply (h ((LinearMap.proj i).comp g)).congr
    exact Eventually.of_forall fun y ↦ congrFun (DFunLike.congr_fun hg (u y)) i

variable (p : ℕ) (E : Object A r)

def omegaRead (a : E.data.Display) (x : X) :
    (valued h p E).V x →ₗ[ℂ] Fin r → Bidegree.Alg a.dim :=
  LinearMap.pi fun i ↦ (readAt h p a.chart x).comp (a.extract x i)

theorem omegaRead_change (a b : E.data.Display) (ha : x ∈ a.base) (hb : x ∈ b.base)
    (v : (valued h p E).V x) (i : Fin r) :
    omegaRead h p E a x v i =
      ∑ j, a.coefficient b i j x •
        Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (omegaRead h p E b x v j) := by
  change readAt h p a.chart x (a.extract x i v) = _
  rw [a.extract_change b hb, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).trans (congrArg
    (fun z ↦ a.coefficient b i j x • z)
    (readAt_change h a.admitted b.admitted (a.source ha) (b.source hb) (b.extract x j v)))

def omegaWindow (z : X) (i : E.data.I) (U : Opens X) : E.data.Display :=
  (E.data.display ⟨n,h.coord z⟩ (h.admitted z) (E.data.localFrame i)).cut U

variable {U : Opens X} {z : X} {i : E.data.I}

theorem omegaRead_window (hx : x ∈ (omegaWindow h E z i U).base)
    (v : (valued h p E).V x) (j : Fin r) :
    omegaRead h p E (omegaWindow h E z i U) x v j =
      fromCoordinates n p ((forms h p).data.read z x
        ((omegaWindow h E z i U).extract x j v)) :=
  readAt_standard h z hx.1.1 _

end Tangent


end ANNS.ChapterIII.ComplexGeometry
