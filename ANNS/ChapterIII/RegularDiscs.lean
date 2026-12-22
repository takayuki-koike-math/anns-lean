module

public import ANNS.ChapterIII.DiscExhaustion

/-! # Choosing the radii in a countable disc cover

The rank of each disc is a natural number. Only finitely many circles
are already present at its turn, so we can avoid all their bad radii.
We only need pairwise finite intersections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ∞ X]

variable {V : X → Set X}

namespace Cover

variable (C : Cover X V)

abbrev Radii (i : C.I) := ↥(Ioo (C.disk i).radius (2 * (C.disk i).radius))

omit [T2Space X] [IsManifold 𝓘(ℂ) ∞ X] in
theorem finite_earlier (n : ℕ) : {i | C.rank i < n}.Finite :=
  (finite_lt_nat n).preimage C.rank.injective.injOn

theorem choose_next (i : C.I) (r : ∀ j, C.rank j < C.rank i → C.Radii j) :
    ∃ t : C.Radii i, ∀ j, ∀ hj : C.rank j < C.rank i,
      ((C.disk j).circle (r j hj) ∩ (C.disk i).circle t).Finite := by
  let J := {j | C.rank j < C.rank i}
  let := (C.finite_earlier (C.rank i)).to_subtype
  choose bad hb hg using fun j : J =>
    DiscChart.finite_bad_radii (C.disk j) (r j j.property)
      ((C.disk j).radius_pos.trans (r j j.property).property.1)
      (r j j.property).property.2.le (C.disk i)
  obtain ⟨t,ht,hn,_⟩ := (C.disk i).exists_radius_avoiding ∅ finite_empty
    (⋃ j, bad j) (finite_iUnion hb)
  exact ⟨⟨t,ht⟩,fun j hj => (hg ⟨j,hj⟩ t ht (fun e => hn (mem_iUnion.mpr ⟨⟨j,hj⟩,e⟩))).1⟩

def radius : ∀ i, C.Radii i :=
  (measure C.rank).wf.fix (C := C.Radii) (fun i r => (C.choose_next i r).choose)

theorem finite_pair {i j : C.I} (h : C.rank j < C.rank i) :
    ((C.disk j).circle (C.radius j) ∩ (C.disk i).circle (C.radius i)).Finite := by
  have he : C.radius i = (C.choose_next i (fun k _ => C.radius k)).choose := by
    unfold radius
    rw [WellFounded.fix_eq]
  rw [he]
  exact (C.choose_next i (fun k _ => C.radius k)).choose_spec j h

end Cover

structure Family (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (V : X → Set X)
    extends Cover X V where
  r : ∀ i, toCover.Radii i
  pair : ∀ i j, i ≠ j → ((disk i).circle (r i) ∩ (disk j).circle (r j)).Finite

theorem make_family (C : Cover X V) : Nonempty (Family X V) := by
  refine ⟨C,C.radius,?_⟩
  intro i j h
  rcases (C.rank.injective.ne h).lt_or_gt with hij | hij
  · exact C.finite_pair hij
  rw [inter_comm]
  exact C.finite_pair hij

end ANNS.ChapterIII.Triangulations.OpenCurve
