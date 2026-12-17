module

public import ANNS.ChapterIII.ChartDifferentials
public import ANNS.ChapterIII.MetricExteriorAgreement
public import ANNS.ChapterIII.ExteriorMetricPull

/-! # ANNS III.2.6. Local representatives of intrinsic fields and their overlap laws -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open OneOne Jacobian NormalCoordinates
open scoped Matrix ComplexOrder

variable {e d c : OpenPartialHomeomorph X (H n)} {z : H n}

open Bidegree

/-- Matrices are recorded once per point, in the chart chosen by A. -/
def matrixIn (h : A.Pure n) (a : X → Mat n) (d : OpenPartialHomeomorph X (H n))
    (z : H n) : Mat n := pull (a (d.symm z)) (h.toPoint d z)

def exteriorIn (h : A.Pure n) (w : X → Alg n) (d : OpenPartialHomeomorph X (H n))
    (z : H n) : Alg n := back (h.toPoint d z) (w (d.symm z))

def fundamental (a : X → Mat n) : X → Alg n := fun x ↦ ppForm singleRow (a x)

theorem matrix_self (a : X → Mat n) (x : X) : h.matrixIn a (h.coord x) (h.coord x x) = a x := by
  rw [matrixIn,h.toPoint_self,(h.coord x).left_inv (h.mem _)]
  simp [pull]

theorem exterior_self (w : X → Alg n) (x : X) : h.exteriorIn w (h.coord x) (h.coord x x) = w x := by
  rw [exteriorIn,h.toPoint_self,(h.coord x).left_inv (h.mem _),back_one]

theorem exterior_fundamental (a : X → Mat n) (e : OpenPartialHomeomorph X (H n)) :
    h.exteriorIn (fundamental a) e = fun z ↦ ppForm singleRow (h.matrixIn a e z) :=
  funext fun _ ↦ back_oneOne _ _

theorem matrix_change (a : X → Mat n) (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between e d).source) :
    h.matrixIn a e z = pullMetric (h.matrixIn a d) (between e d) z := by
  have ht : d.symm (between e d z) = e.symm z := d.left_inv hz.2
  change pull (a (e.symm z)) (h.toPoint e z) =
    pull (pull (a (d.symm (between e d z))) (h.toPoint d (between e d z))) (hol (between e d) z)
  rw [← pull_mul,h.toPoint_change he hd hz,ht]

theorem exterior_change (w : X → Alg n) (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between e d).source) :
    h.exteriorIn w e z = back (hol (between e d) z) (h.exteriorIn w d (between e d z)) := by
  have ht : d.symm (between e d z) = e.symm z := d.left_inv hz.2
  rw [exteriorIn,exteriorIn,back_mul,h.toPoint_change he hd hz,ht]

theorem matrix_near (a : X → Mat n) (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between e d).source) :
    h.matrixIn a e =ᶠ[𝓝 z] pullMetric (h.matrixIn a d) (between e d) :=
  ((between e d).open_source.eventually_mem hz).mono fun _ hy ↦ h.matrix_change a he hd hy

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
