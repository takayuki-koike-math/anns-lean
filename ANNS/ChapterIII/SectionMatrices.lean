module

public import ANNS.ChapterIII.ContinuousSectionValues
public import ANNS.ChapterII.GeometricDescentValues

/-! # ANNS III.2.58. Matrices over the original structure sheaf and their fibre actions -/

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

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

abbrev Data (X : LocRingSpC) (r : ℕ) := Cocycle X.space.toRingedSpace r

abbrev Mat (X : LocRingSpC) (r : ℕ) (D : Opens X.space) :=
  GLr (X := X.space.toRingedSpace) r D

abbrev Coeff (X : LocRingSpC) (r : ℕ) (D : Opens X.space) := Fin r → Sections X.space D

abbrev LinearGroup (r : ℕ) := CousinData.Vector.GLr r

def eval (X : LocRingSpC) {D : Opens X.space} (x : D) : Mat X r D →* LinearGroup r :=
  GeneralLinearGroup.map (X.value x)

def vector (X : LocRingSpC) {D : Opens X.space} (x : D) (s : Coeff X r D) : H r :=
  X.value x ∘ s

theorem act_value (x : D) (g : Mat X r D) (s : Coeff X r D) :
    vector X x (act g s) = eval X x g • vector X x s :=
  funext fun i ↦ (X.value x).map_mulVec g.val s i

theorem eval_res (l : E ≤ D) (x : E) (g : Mat X r D) :
    eval X x (resGL l g) = eval X (D := D) ⟨x.val,l x.property⟩ g := by
  apply Units.ext
  exact Matrix.ext fun i j ↦ value_res (R := X) l (g.val i j) x

theorem vector_res (l : E ≤ D) (x : E) (s : Coeff X r D) :
    vector X x (resVec (X := X.space.toRingedSpace) l s) =
      vector X (D := D) ⟨x.val,l x.property⟩ s :=
  funext fun i ↦ value_res (R := X) l (s i) x

theorem eval_ext (h : IsComplexSpace X) (hr : Reduced X) {g k : Mat X r D}
    (he : ∀ x : D, eval X x g = eval X x k) : g = k := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ReducedFunctions.ext h hr ?_
  intro x
  exact congrArg (fun m : LinearGroup r ↦ m.val i j) (he x)

theorem vector_ext (h : IsComplexSpace X) (hr : Reduced X) {s t : Coeff X r D}
    (he : ∀ x : D, vector X x s = vector X x t) : s = t :=
  funext fun i ↦ ReducedFunctions.ext h hr fun x ↦ congrFun (he x) i

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
