module

public import ANNS.ChapterIII.AtlasFunctions

/-! # ANNS III.2.1. The sheaf of holomorphic functions from an analytic atlas -/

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

/-- Combine the regularity in coordinates with the actual local-ring construction of II.3.90. -/
def functions (A : Atlas X) : Functions (TopCat.of X) where
  good f x := A.Good f x
  zero _ := analyticAt_const
  one _ := analyticAt_const
  add {_ _ _} h k := AnalyticAt.add h k
  mul {_ _ _} h k := AnalyticAt.mul h k
  neg {_ _} h := AnalyticAt.neg h
  const _ _ := analyticAt_const
  cont {_ _} h := Good.continuousAt h
  inv {f x} h hn := AnalyticAt.inv h (by
    change f ((A.chart x).e.symm ((A.chart x).e x)) ≠ 0
    rw [(A.chart x).e.left_inv (A.mem x)]
    exact hn)

abbrev object (A : Atlas X) : LocRingSpC := A.functions.object

abbrev Ring (A : Atlas X) (W : Opens X) := A.functions.ring W

variable {W : Opens X}

def ofGood (A : Atlas X) (W : Opens X) (f : X → ℂ) (hf : ∀ x ∈ W, A.Good f x) :
    A.Ring W :=
  ⟨fun x ↦ f x,TopCat.PrelocalPredicate.sheafifyOf (P := A.functions.represents)
    (U := W) ⟨f,fun y ↦ ⟨hf _ y.property,rfl⟩⟩⟩

theorem section_good (s : A.Ring W) (h : ∀ y : W, s.val y = f y) (hx : x ∈ W) :
    A.Good f x := by
  obtain ⟨V,hv,i,g,hg⟩ := s.property ⟨x,hx⟩
  have hc : A.Good g x := (hg ⟨x,hv⟩).1
  apply hc.congr
  filter_upwards [V.isOpen.mem_nhds hv] with z hz
  exact (hg ⟨z,hz⟩).2.trans (h ⟨z,i.le hz⟩)

def extend (s : A.Ring W) (x : X) : ℂ :=
  if hx : x ∈ W then s.val ⟨x,hx⟩ else 0

@[simp] theorem extend_eq (s : A.Ring W) (x : W) : extend s x = s.val x :=
  dite_eq_left x.property

theorem extend_good (s : A.Ring W) (hx : x ∈ W) : A.Good (extend s) x :=
  section_good s (fun t ↦ (extend_eq s t).symm) hx

theorem mem_iff (A : Atlas X) (W : Opens X) (s : W → ℂ) :
    s ∈ A.Ring W ↔ ∃ f : X → ℂ, (∀ x ∈ W, A.Good f x) ∧ ∀ x : W, f x = s x := by
  constructor
  · intro h
    exact ⟨extend (A := A) ⟨s,h⟩,fun _ hx ↦ extend_good _ hx,fun x ↦ extend_eq _ x⟩
  · rintro ⟨f,hf,h⟩
    exact (funext h : (fun x : W ↦ f x.val) = s) ▸ (ofGood A W f hf).property

theorem value (s : A.Ring W) (x : W) : A.object.value (U := W) x s = s.val x :=
  A.functions.value_point x s

end Atlas

end ANNS.ChapterIII.ComplexGeometry
