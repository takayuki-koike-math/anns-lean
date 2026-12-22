module

public import ANNS.ChapterIII.NaturalHodgeSymbols
public import ANNS.ChapterIII.KahlerCondition
public import ANNS.ChapterIII.FrameMatrixForms

/-! # ANNS III.2.105. Base metric on the existing displays of a holomorphic bundle -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

open Atlas.Pure
open scoped ComplexOrder

/-- Admissible charts of a different dimension have empty source.
The off-dimension branch is used only for the corresponding empty open set. -/
def baseEntries {d : ℕ} (c : OpenPartialHomeomorph X (H d)) : H d → Mat d :=
  if e : d = n then (by subst d; exact b.matrixIn g.val c) else fun _ ↦ 1

theorem baseEntries_eq (c : OpenPartialHomeomorph X (H n)) :
    baseEntries g c = b.matrixIn g.val c := by
  simp [baseEntries]

theorem dim_target {d : ℕ} {c : OpenPartialHomeomorph X (H d)}
    (hc : A.Admits ⟨d,c⟩) {z : H d} (hz : z ∈ c.target) (b : A.Pure n) : d = n :=
  (Atlas.dim_eq hc (c.map_target hz)).symm.trans (b _)

theorem baseEntries_valid {d : ℕ} {c : OpenPartialHomeomorph X (H d)}
    (hc : A.Admits ⟨d,c⟩) {z : H d} (hz : z ∈ c.target) :
    (baseEntries g c z).PosDef ∧ NormalCoordinates.Smooth (baseEntries g c) z := by
  obtain rfl := (dim_target hc hz b).symm
  rw [baseEntries_eq]
  exact ⟨g.in_frame hc hz,g.property.2 _ hc z hz⟩

def Display.baseMetric (a : P.Display) : BaseMetric a.domain where
  m := baseEntries g a.e
  pos _ hz := (baseEntries_valid g a.admitted hz.1).1
  smooth _ hz := (baseEntries_valid g a.admitted hz.1).2

theorem symbol_change (F : Natural) {d l : ℕ}
    {c : OpenPartialHomeomorph X (H d)} {c' : OpenPartialHomeomorph X (H l)}
    (hc : A.Admits ⟨d,c⟩) (hd : A.Admits ⟨l,c'⟩)
    {z : H d} (hz : z ∈ c.target) (ht : c.symm z ∈ c'.source) (v : Alg l) :
    F.act (baseEntries g c z) (back (Jacobian.hol (c' ∘ c.symm) z) v) =
      back (Jacobian.hol (c' ∘ c.symm) z) (F.act (baseEntries g c' (c' (c.symm z))) v) := by
  have e₁ := dim_target hc hz b
  have e₂ := dim_target hd (c'.map_source ht) b
  subst d
  subst l
  have he : z ∈ (between c c').source := ⟨hz,ht⟩
  rw [baseEntries_eq,baseEntries_eq,b.matrix_change g.val hc hd he]
  exact F.transform (g.in_frame hd ((between c c').map_source he).1)
    ((Atlas.Pure.transition hc hd).det_ne he) v

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
