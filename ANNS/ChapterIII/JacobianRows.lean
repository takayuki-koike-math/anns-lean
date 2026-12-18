module

public import ANNS.ChapterIII.JacobianTangents

/-! # ANNS III.2.52. The Jacobian of local generators is the differential of the tuple of functions -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

variable (s : Fin m → Sections (model D).space W)

def tuple (s : Fin m → Sections (model D).space W) (z : H n) : H m :=
  fun j ↦ Euclidean.extend W (s j) z

def germs (s : Fin m → Sections (model D).space W) (hp : p ∈ W) :
    Fin m → LocalRing (model D) p := fun j ↦ germAt (model D) hp (s j)

theorem analytic_tuple (hp : p ∈ W) : AnalyticAt ℂ (tuple s) p.val :=
  (analyticAt_pi_iff (f := fun j ↦ Euclidean.extend W (s j))).mpr
    fun j ↦ Euclidean.analytic hp (s j)

theorem rows_eq (hp : p ∈ W) : Rows p (germs s hp) = fderiv ℂ (tuple s) p.val := by
  apply ContinuousLinearMap.ext
  intro v
  funext j
  let P : H m →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have he := (P.hasFDerivAt.comp p.val (analytic_tuple s hp).differentiableAt.hasFDerivAt).fderiv
  change differential p (germAt (model D) hp (s j)) v = fderiv ℂ (tuple s) p.val v j
  rw [differential_section hp (s j)]
  exact congrArg (fun L : H n →L[ℂ] ℂ ↦ L v) he

theorem zero_tuple (J : DefiningIdeal (model D)) (q : J.base) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq) :
    tuple s q.val.val = 0 := by
  funext i
  change Euclidean.extend W (s i) q.val.val = 0
  rw [Euclidean.value hq]
  apply ((model D).value_eq_zero (U := W) ⟨q.val,hq⟩ _).mpr
  apply J.proper_le q.property
  rw [hs,generatedAt]
  exact Ideal.subset_span (Set.mem_range_self i)

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
