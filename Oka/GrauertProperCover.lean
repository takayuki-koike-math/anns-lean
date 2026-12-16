module

public import Oka.SteinIntersections

/-! Shrunken Stein covers near a fibre. Properness is used twice, to take a
finite subcover over the point and to cover an entire neighbourhood of it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}


/-- The index set also works for the smaller opens, even after moving the
base point a little. The empty fibre is allowed. -/
structure PairCover (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) where
  I : Type
  s : Finset I
  large : I → Opens X
  small : I → Opens X
  bigStein : ∀ i, SteinOpen A (large i)
  smallStein : ∀ i, SteinOpen A (small i)
  compact : ∀ i, IsCompact (closure (small i : Set X))
  inside : ∀ i, closure (small i : Set X) ⊆ large i
  base : Opens Y
  mem : p ∈ base
  covers : pre f base ≤ s.sup small

theorem neighbourhood (h : IsProperMap f) {D : Opens X}
    (hc : ∀ x : Fiber f p, x.val ∈ D) : ∃ V : Opens Y, p ∈ V ∧ pre f V ≤ D := by
  let V : Opens Y := ⟨(f '' (D : Set X)ᶜ)ᶜ,(h.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V,?_,?_⟩
  · rintro ⟨x,hx,hf⟩
    exact hx (hc ⟨x,hf⟩)
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

theorem pairCover [T2Space X] [LocallyCompactSpace X] (a : Atlas A)
    (h : IsProperMap f) (p : Y) : Nonempty (PairCover A f p) := by
  have hc : IsCompact (Fiber f p) := h.isCompact_preimage (isCompact_singleton (x := p))
  have ex (x : Fiber f p) : ∃ L S : Opens X, SteinOpen A L ∧ SteinOpen A S ∧ x.val ∈ S ∧
      IsCompact (closure (S : Set X)) ∧ closure (S : Set X) ⊆ L := by
    obtain ⟨L,_,hx,hl⟩ := a x ⊤ trivial
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset L.isOpen hx
    obtain ⟨S,i,hs,he⟩ := a x ⟨interior K,isOpen_interior⟩ hi
    have le : closure (S : Set X) ⊆ K :=
      closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed
    exact ⟨L,S,hl,he,hs,hK.of_isClosed_subset isClosed_closure le,le.trans hk⟩
  choose L S hl hs hm hk hi using ex
  obtain ⟨s,he⟩ := hc.elim_finite_subcover (fun x => (S x : Set X)) (fun x => (S x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩)
  obtain ⟨V,hv,hV⟩ := neighbourhood (p := p) (D := s.sup S) h (by
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (he x.property)
    exact (show S y ≤ s.sup S from Finset.le_sup hy) hxy)
  exact ⟨⟨Fiber f p,s,L,S,hl,hs,hk,hi,V,hv,hV⟩⟩

namespace PairCover
variable (C : PairCover A f p)

theorem large_covers : pre f C.base ≤ C.s.sup C.large := by
  apply C.covers.trans
  apply Finset.sup_le
  intro i hi
  exact (show C.small i ≤ C.large i from fun _ h => C.inside i (subset_closure h)).trans
    (Finset.le_sup hi)

theorem intersect_inside (s : Finset C.I) :
    closure (↑(s.inf C.small) : Set X) ⊆ ↑(s.inf C.large) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact fun _ _ => trivial
  | @insert i s _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact fun _ hx => ⟨C.inside i (closure_mono inter_subset_left hx),
      ih (closure_mono inter_subset_right hx)⟩

theorem intersect_compact (s : Finset C.I) (hs : s.Nonempty) :
    IsCompact (closure (↑(s.inf C.small) : Set X)) := by
  obtain ⟨i,hi⟩ := hs
  exact (C.compact i).of_isClosed_subset isClosed_closure (closure_mono
    (show (↑(s.inf C.small) : Set X) ⊆ C.small i from Finset.inf_le (f := C.small) hi))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {M : SheafOfModules.{0} A.R}

theorem acyclic (g : Map A B f) (hM : Coherent A.R M) (hv : SteinOpen B V) :
    Intersections (Acyclic M) C.large C.s (pre f V) ∧
      Intersections (Acyclic M) C.small C.s (pre f V) :=
  ⟨fun t _ ht => ((finite_stein _ C.bigStein t ht).graph g hv).acyclic hM,
    fun t _ ht => ((finite_stein _ C.smallStein t ht).graph g hv).acyclic hM⟩

theorem exact (g : Map A B f) (hM : Coherent A.R M) (hv : SteinOpen B V)
    (i : V ≤ C.base) (J : InjectiveResolution M) {n : ℕ} (hn : C.s.card ≤ n+1) :
    Resolution.ExactOn J (pre f V) n :=
  cover_vanish J C.small C.s ((pre_le f i).trans C.covers) (C.acyclic g hM hv).2 hn

end PairCover

end Oka.Grauert
