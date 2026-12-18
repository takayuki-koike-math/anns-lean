module

public import ANNS.ChapterIII.PrimeDivisor

/-! # ANNS III.2.59. Locally finite formal integer sums, addition, effectivity and support -/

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

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

def Admissible (m : Component R → ℤ) : Prop :=
  ∀ x : R.space, ∃ U ∈ 𝓝 x, {P : Component R | m P ≠ 0 ∧ (P.val ∩ U).Nonempty}.Finite

def group (R : LocRingSpC) : AddSubgroup (Component R → ℤ) where
  carrier := {m | Admissible m}
  zero_mem' x := ⟨univ,univ_mem,by simp⟩
  neg_mem' := by
    intro m hm x
    obtain ⟨U,hU,hf⟩ := hm x
    exact ⟨U,hU,by simpa only [Pi.neg_apply,neg_ne_zero] using hf⟩
  add_mem' := by
    intro m n hm hn x
    obtain ⟨U,hU,hf⟩ := hm x
    obtain ⟨V,hV,hg⟩ := hn x
    refine ⟨U ∩ V,inter_mem hU hV,(hf.union hg).subset ?_⟩
    rintro P ⟨hne,y,hy,h₁,h₂⟩
    by_cases h : m P = 0
    · exact Or.inr ⟨by simpa [h] using hne,y,hy,h₂⟩
    exact Or.inl ⟨h,y,hy,h₁⟩

abbrev Divisor (R : LocRingSpC) := ↥(group R)

variable {L M : Divisor R}

def Effective (L : Divisor R) : Prop := ∀ P, 0 ≤ L.val P

def support (L : Divisor R) : Set R.space :=
  {x | ∃ P : Component R, L.val P ≠ 0 ∧ x ∈ P.val}

theorem ext (h : ∀ P, L.val P = M.val P) : L = M := Subtype.ext (funext h)

theorem definition_2_59 (L M : Divisor R) :
    Admissible L.val ∧ (∀ P, (L + M).val P = L.val P + M.val P) ∧
    (Effective L ↔ ∀ P, 0 ≤ L.val P) ∧ support L = ⋃ P, ⋃ (_ : L.val P ≠ 0), P.val := by
  refine ⟨L.property,fun _ ↦ rfl,Iff.rfl,?_⟩
  ext y
  simp only [support,mem_ofPred_eq,mem_iUnion,exists_prop]

def piece (L : Divisor R) (P : Component R) : Set R.space :=
  {x | L.val P ≠ 0 ∧ x ∈ P.val}

theorem locallyFinite (L : Divisor R) : LocallyFinite (piece L) := by
  intro x
  obtain ⟨U,hU,hf⟩ := L.property x
  refine ⟨U,hU,hf.subset ?_⟩
  rintro P ⟨y,⟨hne,hy⟩,h⟩
  exact ⟨hne,y,hy,h⟩

theorem piece_closed (L : Divisor R) (P : Component R) : IsClosed (piece L P) := by
  by_cases h : L.val P = 0
  · simp [piece,h]
  simpa [piece,h] using Component.closed P

theorem support_closed (L : Divisor R) : IsClosed (support L) := by
  have e : support L = ⋃ P, piece L P := by
    ext x
    simp [support,piece]
  rw [e]
  exact (locallyFinite L).isClosed_iUnion (piece_closed L)

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
