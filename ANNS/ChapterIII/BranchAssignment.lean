module

public import ANNS.ChapterIII.RegularComponents

/-! # ANNS III.2.45. Only the finitely many branches at a point can contribute nearby -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

def pieces (R : LocRingSpC) : Set (Set R.space) :=
  {U | ∃ p ∈ regularSet R, part R p = U}

theorem piece_iff : E ∈ pieces R ↔ ∃ p ∈ regularSet R, connectedComponentIn (regularSet R) p = E :=
  Iff.rfl

theorem piece_disjoint (R : LocRingSpC) :
    Pairwise (fun i j : pieces R ↦ Disjoint i.val j.val) := by
  rintro ⟨_,p,_,rfl⟩ ⟨_,q,_,rfl⟩ hn
  exact Set.disjoint_left.mpr fun _ hp hq ↦ hn (Subtype.ext ((part_eq hp).trans (part_eq hq).symm))

theorem piece_cover (R : LocRingSpC) : ⋃ i : pieces R, i.val = regularSet R := by
  apply Subset.antisymm
  · apply iUnion_subset
    rintro ⟨_,p,_,rfl⟩
    exact part_sub R p
  exact fun p hp ↦ mem_iUnion.mpr ⟨⟨_,p,hp,rfl⟩,mem_part hp⟩

def family (R : LocRingSpC) (i : pieces R) : Set R.space := closure i.val

theorem regular_inter (h : IsComplexSpace R) (i : pieces R) :
    family R i ∩ regularSet R = i.val := by
  obtain ⟨_,p,_,rfl⟩ := i
  exact part_closed_in_regular h p

theorem family_injective (h : IsComplexSpace R) : Function.Injective (family R) := by
  intro i j e
  apply Subtype.ext
  rw [← regular_inter h i,← regular_inter h j,e]


theorem branch_in_family (h : IsComplexSpace R) {Q : SetGerm R p}
    (hq : Branches.Component R p ⊤ Q) :
    ∃ i : pieces R, p ∈ family R i ∧ Q ≤ setGerm R p (family R i) := by
  obtain ⟨C,hc,_,hr,_,hp,he⟩ := branch_piece h hq univ_mem
  obtain ⟨z,hz⟩ := hc.nonempty
  let i : pieces R := ⟨_,z,hr hz,rfl⟩
  have hi : closure C ⊆ family R i :=
    closure_mono (hc.isPreconnected.subset_connectedComponentIn hz hr)
  exact ⟨i,hi hp,he.ge.trans (Branches.set_le.mpr (Eventually.of_forall fun _ ↦ @hi _))⟩

theorem family_cover (h : IsComplexSpace R) : ⋃ i, family R i = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨Q,hQ,_⟩ := (Dimension.component_max h p).1
  obtain ⟨i,hi,_⟩ := branch_in_family h hQ
  exact mem_iUnion.mpr ⟨i,hi⟩

theorem finite_trace (h : IsComplexSpace R) (x : R.space) :
    ∃ I : Set (pieces R), I.Finite ∧ (∀ i ∈ I, x ∈ family R i) ∧
      (⋃ i ∈ I, family R i) ∈ 𝓝 x := by
  let s := Branches.components h (Branches.analytic_top h x)
  choose i hi hs using fun Q : s ↦ branch_in_family h
    ((Branches.mem_components h (Branches.analytic_top h x)).mp Q.property)
  let I := range i
  let T := ⋃ j ∈ I, family R j
  have he : (⊤ : SetGerm R x) ≤ setGerm R x T := by
    conv_lhs => rw [← Branches.decompose h (Branches.analytic_top h x)]
    apply Finset.sup_le
    intro Q hq
    let q : s := ⟨Q,hq⟩
    exact (hs q).trans (Branches.set_le.mpr (Eventually.of_forall fun _ hy ↦
      mem_iUnion₂.mpr ⟨i q,mem_range_self q,hy⟩))
  exact ⟨I,finite_range i,by rintro _ ⟨q,rfl⟩; exact hi q,
    ((Branches.set_le (A := Set.univ)).mp he).mono fun _ hy ↦ hy trivial⟩

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
