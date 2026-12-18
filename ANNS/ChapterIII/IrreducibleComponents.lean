module

public import ANNS.ChapterIII.ComponentFamily

/-! # ANNS III.2.45. The global irreducible decomposition for any complex space -/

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

theorem piece_properties (h : IsComplexSpace R) (i : pieces R) :
    IsOpen i.val ∧ IsConnected i.val ∧ family R i ∩ regularSet R = i.val := by
  refine ⟨?_,?_,regular_inter h i⟩
  · obtain ⟨_,p,_,rfl⟩ := i
    exact part_open h p
  obtain ⟨_,p,hp,rfl⟩ := i
  exact part_connected hp

theorem family_properties (h : IsComplexSpace R) (i : pieces R) :
    IsClosed (family R i) ∧ AnalyticSubset R (family R i) ∧ Irreducible R (family R i) := by
  have hi := (family_mem h i).1
  exact ⟨analytic_closed hi.1,hi.1,hi.2.1⟩

theorem maximal_iff (h : IsComplexSpace R) :
    Maximal (fun A ↦ AnalyticSubset R A ∧ Irreducible R A) Z ↔
      ∃! i, family R i = Z := by
  have hm : Maximal (fun A ↦ AnalyticSubset R A ∧ Irreducible R A) Z ↔ Z ∈ components R univ :=
    ⟨fun hz ↦ ⟨⟨hz.1.1,hz.1.2,subset_univ _⟩,fun _ ht ↦ hz.2 ⟨ht.1,ht.2.1⟩⟩,
      fun hz ↦ ⟨⟨hz.1.1,hz.1.2.1⟩,fun _ ht ↦ hz.2 ⟨ht.1,ht.2,subset_univ _⟩⟩⟩
  rw [hm,← family_range h]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨i,hi,fun j hj ↦ family_injective h (hj.trans hi.symm)⟩,
    fun e ↦ e.exists⟩

theorem on_compact (h : IsComplexSpace R) (hk : IsCompact E) :
    {i | (family R i ∩ E).Nonempty}.Finite :=
  (family_finite h).finite_nonempty_inter_compact hk

theorem theorem_2_45 (h : IsComplexSpace R) :
    regularSet R = topology R '' regular (object R) ∧
    IsOpen (regularSet R) ∧ Dense (regularSet R) ∧
    (⋃ i : pieces R, i.val) = regularSet R ∧
    Pairwise (fun i j : pieces R ↦ Disjoint i.val j.val) ∧
    (∀ i : pieces R, IsOpen i.val ∧ IsConnected i.val ∧ family R i ∩ regularSet R = i.val) ∧
    LocallyFinite (family R) ∧
    (∀ i, IsClosed (family R i) ∧ AnalyticSubset R (family R i) ∧ Irreducible R (family R i)) ∧
    (⋃ i, family R i) = univ ∧
    ∀ Z, Maximal (fun A ↦ AnalyticSubset R A ∧ Irreducible R A) Z ↔ ∃! i, family R i = Z :=
  ⟨regularSet_eq R,regularSet_open R,regularSet_dense h,piece_cover R,piece_disjoint R,
    piece_properties h,family_finite h,family_properties h,family_cover h,fun _ ↦ maximal_iff h⟩

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
