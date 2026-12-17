module

public import ANNS.ChapterIII.AveragedValues
public import ANNS.ChapterIII.SmoothRealCoordinates

/-! # ANNS III.2.22. A smooth real form from an arbitrary family on larger intersections -/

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

variable {X Y : TopCat.{0}}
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

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

namespace Cutoffs

variable {P} {ι : Type} {Q : ι → Opens X} (w : P.Cutoffs Q)

variable {D : ι → Opens X} (s : ∀ i, P.RealForms (D i) k)
    (hD : ∀ i, Q i ⊓ U ≤ D i)

include hD in
theorem average_smooth (a : P.Display) (z : H a.dim) (hz : z ∈ a.domain)
    (hu : a.e.symm z ∈ U) (l : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun y ↦ l (w.average s a (a.e.symm y))) z := by
  let f (j : ι × P.Display) (y : H a.dim) :=
    (w.normWeight j (a.e.symm y) : ℂ) * l (realAt (s j.1) a (a.e.symm y))
  have ht (j : ι × P.Display) (hj : j ∈ w.ref.fintsupport (a.e.symm z)) :
      ContDiffAt ℝ ∞ (f j) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((w.smooth_weight j a).contDiffAt (a.domain.isOpen.mem_nhds hz))).mul
      (realAt_smooth _ _ hz (hD _ ⟨w.cover _ j hj,hu⟩) l)
  refine (ContDiffAt.sum (f := f) ht).congr_of_eventuallyEq ?_
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually (w.average_local s a _)] with y hy
  rw [hy,map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul l _ _

include hD in
theorem average_field : P.IsRealField U k (w.average s) where
  pure a _ hx hu := w.average_pure s a hx (fun i hi ↦ hD i ⟨hi,hu⟩)
  bar a x _ _ := w.average_real s a x
  coords a b e _ ha hu := w.average_coords s a b e ha (fun i hi ↦ hD i ⟨hi,hu⟩)
  smooth a _ hz hu := smooth_values a (w.average_smooth s hD a) hz hu

def combine : P.RealForms U k := ((w.average_field s hD).assemble.exists).choose

theorem combine_eq (a : P.Display) (hx : x ∈ a.base) (hu : x ∈ U) :
    realAt (w.combine s hD) a x = w.average s a x :=
  ((w.average_field s hD).assemble.exists).choose_spec a x hx hu

end Cutoffs


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
