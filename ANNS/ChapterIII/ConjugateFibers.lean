module

public import ANNS.ChapterIII.SmoothFiberCoordinates

/-! # ANNS III.2.18. Conjugate complex fibers and their coordinate descriptions. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open scoped TensorProduct ComplexConjugate

/-- An element represents the conjugate of the corresponding vector in V. -/
def Bar (V : Type) := V

namespace Bar

variable {D : Type} [AddCommGroup D] [Module ℂ D]

instance : AddCommGroup (Bar D) := inferInstanceAs (AddCommGroup D)

instance : Module ℂ (Bar D) := Module.compHom D (starRingEnd ℂ)

def star (v : D) : Bar D := v

def unstar (v : Bar D) : D := v

theorem star_smul (a : ℂ) (v : D) : star (a • v) = conj a • star v := by
  change a • v = conj (conj a) • v
  rw [starRingEnd_self_apply]

def read (f : D →ₗ[ℂ] H r) : Bar D →ₗ[ℂ] H r where
  toFun v i := conj (f (unstar v) i)
  map_add' v w := by
    funext i
    change conj (f (unstar v + unstar w) i) = _
    simp only [map_add,Pi.add_apply]
  map_smul' a v := by
    funext i
    change conj (f (conj a • unstar v) i) = a * conj (f (unstar v) i)
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,starRingEnd_self_apply]

def write (f : H r →ₗ[ℂ] D) : H r →ₗ[ℂ] Bar D where
  toFun w := star (f (conj w))
  map_add' v w := by rw [map_add,map_add]; rfl
  map_smul' a v := by
    change star (f (conj (a • v))) = a • star (f (conj v))
    rw [show conj (a • v) = conj a • conj v by
      funext i
      exact map_mul (starRingEnd ℂ) a (v i),map_smul,star_smul,starRingEnd_self_apply]

theorem read_write (f : D →ₗ[ℂ] H r) (g : H r →ₗ[ℂ] D) (v : H r) :
    read f (write g v) = conj (f (g (conj v))) := rfl

end Bar

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
