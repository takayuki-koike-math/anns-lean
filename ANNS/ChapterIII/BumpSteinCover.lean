module

public import Oka.GrauertProperCover

/-! # ANNS III.2.160. A pair of finite Stein families adapted to an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open Oka.Grauert Oka.Stein Set
variable {X : Type} [TopologicalSpace X] {A : Functions X}
    {U V W : Opens X} {x : X}

/-- Only a local condition on the boundary. The ambient neighbourhood
    need not be Stein, let alone a domain in affine space. -/
def LocallyStein (A : Functions X) (U : Opens X) : Prop :=
  ∀ x ∈ frontier (U : Set X), ∃ B : Opens X, x ∈ B ∧ SteinOpen A (B ⊓ U)

variable [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] in
theorem LocallyStein.near (a : Atlas A) (l : LocallyStein A U)
    (hx : x ∈ closure (U : Set X)) :
    ∃ B : Opens X, x ∈ B ∧ SteinOpen A (B ⊓ U) := by
  by_cases i : x ∈ U
  · obtain ⟨B,t,b,s⟩ := a x U i
    exact ⟨B,b,by rw [inf_eq_left.mpr t]; exact s⟩
  exact l x ⟨hx,fun h => i (interior_subset h)⟩

theorem local_pair (a : Atlas A) (l : LocallyStein A U)
    (hx : x ∈ closure (U : Set X)) (i : x ∈ W) :
    ∃ B S : Opens X, B ≤ W ∧ SteinOpen A B ∧ x ∈ S ∧ SteinOpen A (S ⊓ U) ∧
        IsCompact (closure (S : Set X)) ∧ closure (S : Set X) ⊆ B := by
  obtain ⟨D,b,d⟩ := l.near a hx
  obtain ⟨B,t,g,e⟩ := a x (W ⊓ D) ⟨i,b⟩
  obtain ⟨K,k,p,f⟩ := exists_compact_subset B.isOpen g
  obtain ⟨S,u,m,r⟩ := a x ⟨interior K,isOpen_interior⟩ p
  have c : closure (S : Set X) ⊆ K :=
    closure_minimal (fun _ z => interior_subset (u z)) k.isClosed
  have j : S ≤ D := fun _ z => (t (f (c (subset_closure z)))).2
  have h : S ⊓ (D ⊓ U) = S ⊓ U := by rw [← inf_assoc,inf_eq_left.mpr j]
  exact ⟨B,S,t.trans inf_le_left,e,m,h ▸ r.inter d,k.of_isClosed_subset isClosed_closure c,c.trans f⟩

/-- The big family covers a neighbourhood of the closure, the small
    family covers precisely U, with the same finite index set. -/
structure SteinCover (A : Functions X) (U W : Opens X) where
  I : Type
  [finite : Finite I]
  big : I → Opens X
  small : I → Opens X
  outer : ∀ i, SteinOpen A (big i)
  inner : ∀ i, SteinOpen A (small i)
  compact : ∀ i, IsCompact (closure (small i : Set X))
  inside : ∀ i, closure (small i : Set X) ⊆ big i
  covers : iSup small = U
  enlarges : closure (U : Set X) ⊆ (iSup big : Opens X)
  within : iSup big ≤ W

attribute [instance] SteinCover.finite

theorem stein_cover (a : Atlas A) (l : LocallyStein A U)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W) :
    Nonempty (SteinCover A U W) := by
  choose B S j o m t r b using fun x : closure (U : Set X) =>
    local_pair a l x.property (i x.property)
  obtain ⟨s,e⟩ := k.elim_finite_subcover (fun x => (S x : Set X)) (fun x => (S x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,m _⟩)
  have c (x : X) (hx : x ∈ closure (U : Set X)) : ∃ z : s, x ∈ S z.val := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (e hx)
    exact ⟨⟨z,hz⟩,h⟩
  have u (z) : closure ((S z ⊓ U : Opens X) : Set X) ⊆ closure (S z : Set X) :=
    closure_mono inter_subset_left
  refine ⟨{ I := ↥s
            big := fun z => B z.val
            small := fun z => S z.val ⊓ U
            outer := fun z => o z.val
            inner := fun z => t z.val
            compact := fun z => (r z.val).of_isClosed_subset isClosed_closure (u z.val)
            inside := fun z => (u z.val).trans (b z.val)
            covers := ?_
            enlarges := ?_
            within := iSup_le (fun z => j z.val) }⟩
  · refine le_antisymm (iSup_le (fun _ => inf_le_right)) ?_
    intro x hx
    obtain ⟨z,h⟩ := c x (subset_closure hx)
    exact Opens.mem_iSup.mpr ⟨z,h,hx⟩
  · intro x hx
    obtain ⟨z,h⟩ := c x hx
    exact Opens.mem_iSup.mpr ⟨z,b z.val (subset_closure h)⟩

end ANNS.ChapterIII.Bumping

