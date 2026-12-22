module

public import ANNS.ChapterIII.GlobalLeviMatrix

/-! # ANNS III.2.113. The metric obtained by adding the Levi form of the shifted square -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

open Plurisubharmonic Plurisubharmonic.Chain Plurisubharmonic.Strict
open Levi Hypersurface
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

variable {φ : X → ℝ} (hφ : PshExhaustion A φ) {s : ℝ} (hs : ∀ x,1 ≤ φ x + s)

def boosted (s : ℝ) : X → Mat n := a.val + globalLevi h (shifted s ∘ φ)

include hφ in
theorem boosted_chart (s : ℝ) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    h.matrixIn (a.boosted (φ := φ) s) c =ᶠ[𝓝 z]
      h.matrixIn a.val c + matrix (shifted s ∘ (φ ∘ c.symm)) := by
  filter_upwards [globalLevi_near (h := h) (shifted_realC hφ s) hc hz] with y hy
  change _ = h.matrixIn a.val c y + matrix ((shifted s ∘ φ) ∘ c.symm) y
  rw [← hy]
  simp only [boosted,matrixIn,pull,Pi.add_apply,Matrix.transpose_add,Matrix.mul_add,
    Matrix.add_mul]

include hφ hs in
theorem boosted_pos (x : X) : (a.boosted (φ := φ) s x).PosDef := by
  apply (a.property.1 x).add_posSemidef
  have hx := (h.coord x).map_source (h.mem x)
  apply shifted_pos _ ((hφ.coord_smooth (h.admitted x) hx).of_le (by simp))
    (hφ.semipositive (h.admitted x) hx)
  exact zero_le_one.trans (hs _)

def ofExhaustion : Metric h := by
  refine ⟨a.boosted (φ := φ) s,a.boosted_pos hφ hs,?_⟩
  intro c hc z hz i j
  have h₁ := a.property.2 c hc z hz i j
  have h₂ := hessian_smooth ((shifted_smooth s).contDiffAt.comp z (hφ.coord_smooth hc hz)) i j
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [a.boosted_chart hφ s hc hz] with y hy
  exact congrArg (fun m : Mat n ↦ m i j) hy

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
