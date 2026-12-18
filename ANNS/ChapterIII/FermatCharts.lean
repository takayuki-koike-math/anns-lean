module

public import ANNS.ChapterIII.FermatDifferential
public import ANNS.ChapterIII.IndependentEquations

/-! # ANNS III.2.53. Independent equations in projective charts, without a parametrization -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace Fermat

theorem local_equations (p : curve) : IndependentEquations P p 1 := by
  obtain ⟨j,hj⟩ := cover_point p.val
  let g := fun z : H 2 ↦ fun _ : Fin 1 ↦ equation z
  refine ⟨affine (pivot j),standard_chart j,hj,g,
    (analyticAt_pi_iff (f := fun _ : Fin 1 ↦ equation)).mpr (fun _ ↦ hol _),?_,?_⟩
  · rw [linearIndependent_unique_iff]
    exact independent ((chart_iff j hj).mp p.property)
  filter_upwards [(affine (pivot j)).e.open_source.eventually_mem hj] with q hq
  exact (chart_iff j hq).trans ⟨fun e ↦ funext fun _ ↦ e,fun e ↦ congrFun e 0⟩

theorem frames (p : curve) : Nonempty (Slice.Frame P p 1 1) := by
  obtain ⟨d,hd,hf⟩ := (local_equations p).frame
  change 2 = d+1 at hd
  have : d = 1 := by omega
  exact this ▸ hf

theorem submanifold : IsSubmanifold P curve :=
  ⟨closed,fun p ↦ ⟨1,1,frames p⟩⟩

theorem dimension (p : curve) : submanifold.atlas.dim p = 1 := by
  obtain ⟨a⟩ := frames p
  exact (submanifold.dimension_eq a a.here).1

end Fermat

end ANNS.ChapterIII.ComplexGeometry
