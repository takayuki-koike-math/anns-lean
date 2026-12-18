module

public import Oka.NormalizeComponentBound

/-! The map on analytic branches over every point of an arbitrary modification. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

/-- A point of the normalized source over an already specified point of a fibre. -/
def through (y : Fiber j p) (w : Points B y.val) : Fiber (projection B ≫ j) p :=
  ⟨w.val,(congrArg j (show w.val.base = y.val from w.property)).trans y.property⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem through_base (y : Fiber j p) (w : Points B y.val) :
    sourceFibre B j p (through y w) = y := Subtype.ext w.property

def fibreKernel (u : Grauert.Map B A j) (y : Fiber j p) : Ideal (baseStalk A p) :=
  RingHom.ker (TraceTensor.alongHom u.ringMap p y)

namespace IsModification

/-- The image of a source branch in the normalized base. -/
def branchOver (y : Fiber j p) (w : Points B y.val) : Points A p :=
  h.coverBranches p (ConnectedComponents.mk (through y w))

theorem branchOver_val (y : Fiber j p) (w : Points B y.val) :
    (h.branchOver y w).val = induced h.target h.source u h.dense_normal_part w.val := by
  have := second h.source
  exact h.normalize_source.componentsEquiv_mk (normal h.source) (through y w)

theorem branchOver_component (y : Fiber j p) (w : Points B y.val) :
    h.branchComponent p (h.branchOver y w) = ConnectedComponents.mk y := by
  rw [branchOver,h.branchComponent_mk,through_base]

theorem branches_cover (z : Points A p) :
    ∃ (y : Fiber j p) (w : Points B y.val), h.branchOver y w = z := by
  obtain ⟨i,rfl⟩ := (h.coverBranches p).surjective z
  obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe i
  exact ⟨sourceFibre B j p v,⟨v.val,rfl⟩,rfl⟩

theorem branchOver_kernel (y : Fiber j p) (w : Points B y.val) :
    branchIdeal (h.branchOver y w) =
      RingHom.ker ((branchMap w).comp (TraceTensor.alongHom u.ringMap p y)) := by
  have := second h.source
  have i := h.normalize_source.componentsMinimal_mk (normal h.source) (through y w)
  rw [along_comp ((projectionMap B).comp u) (projectionMap B) u rfl (through y w) y
    (show projection B (through y w).val = y.val from w.property)] at i
  exact i

end IsModification
end Oka.Grauert.Normalize
