module

public import ANNS.ChapterIII.ExceptionalLocus
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS III.2.15. Centered coordinates in positive dimension on a possibly mixed-dimensional manifold. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

/-- The point has dimension n+1, with no hypothesis on the other components. -/
structure Center (A : Atlas X) (p : X) (n : ℕ) where
  e : OpenPartialHomeomorph X (H (n+1))
  admitted : A.Admits ⟨n+1,e⟩
  mem : p ∈ e.source
  zero : e p = 0

namespace Center

def ofChart (a : Chart X) (h : a.dim = n+1) (ha : A.Admits a) (hp : p ∈ a.e.source) :
    Center A p n := by
  cases a with
  | mk d f =>
    change d = n+1 at h
    subst d
    exact ⟨f.trans (translate (f p)),admits_shift ha _,⟨hp,mem_univ _⟩,sub_self _⟩

def choose (h : A.dim p = n+1) : Center A p n :=
  ofChart (A.chart p) h (A.admits_chart p) (A.mem p)

variable (c : Center A p n)

include c in
theorem dimension : A.dim p = n+1 := dim_eq c.admitted c.mem

theorem good {x : X} (hx : x ∈ c.e.source) : A.Good c.e x :=
  good_chart c.admitted hx

theorem inverse {v : H (n+1)} (hv : v ∈ c.e.target) :
    (plain (n+1)).RegularAt A c.e.symm v :=
  inverse_regular c.admitted hv

theorem target : (0 : H (n+1)) ∈ c.e.target := c.zero ▸ c.e.map_source c.mem

theorem origin : c.e.symm 0 = p := by rw [← c.zero,c.e.left_inv c.mem]

theorem eq_iff {x : X} (hx : x ∈ c.e.source) : c.e x = 0 ↔ x = p :=
  ⟨fun h ↦ c.e.injOn hx c.mem (h.trans c.zero.symm),fun h ↦ h.symm ▸ c.zero⟩

theorem inverse_iff {v : H (n+1)} (hv : v ∈ c.e.target) : c.e.symm v = p ↔ v = 0 :=
  ⟨fun h ↦ c.e.symm.injOn hv c.target (h.trans c.origin.symm),fun h ↦ h.symm ▸ c.origin⟩

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
