module

public import ANNS.ChapterIII.CoherentCechRestriction
public import Oka.GrauertProperCover
public import Oka.PointBase
public import Oka.CechLayers

/-! # Finite pairs of Stein covers on a compact complex space, retaining its original structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
open Oka.Grauert.Serre

theorem stein_intersections (h : ∀ i, SteinOpen X.A (U i))
    {q : ℕ} (t : Fin (q+1) → ι) : SteinOpen X.A (patch U t) := by
  have e : patch U t = Finset.univ.inf (fun i ↦ U (t i)) := by
    refine le_antisymm (Finset.le_inf fun i _ _ hx ↦ hx i) ?_
    intro x hx i
    exact (Finset.inf_le (f := fun j ↦ U (t j)) (Finset.mem_univ i)) hx
  rw [e]
  exact Oka.Grauert.finite_stein _ (fun i ↦ h (t i)) _ ⟨0,Finset.mem_univ _⟩

theorem intersection_acyclic [CompactSpace X] [Models M] (h : ∀ i, SteinOpen X.A (U i))
    {q : ℕ} (t : Fin (q+1) → ι) : Oka.Grauert.Acyclic M (patch U t) :=
  Layers.acyclic (T := X.T) (Models.coherent (M := M)) isCompact_univ
    (subset_univ _) (stein_intersections h t)

/-- Both families cover, with a common finite index set and Stein multiple intersections. -/
structure SteinPair (X : AnalyticSpace) where
  I : Type
  [finite : Finite I]
  large : I → Opens X
  small : I → Opens X
  outer : ∀ i, SteinOpen X.A (large i)
  inner : ∀ i, SteinOpen X.A (small i)
  inside : ∀ i, closure (small i : Set X) ⊆ large i
  covers : iSup small = ⊤

attribute [instance] SteinPair.finite

theorem stein_pair (X : AnalyticSpace) [CompactSpace X] : Nonempty (SteinPair X) := by
  let p : Pt := ⟨0,trivial⟩
  obtain ⟨C⟩ := pairCover X.atlas (f := terminal X) proper_terminal p
  refine ⟨{ I := ↥C.s
            large := fun i ↦ C.large i.val
            small := fun i ↦ C.small i.val
            outer := fun i ↦ C.bigStein i.val
            inner := fun i ↦ C.smallStein i.val
            inside := fun i ↦ C.inside i.val
            covers := ?_ }⟩
  have l : C.s.sup C.small ≤ ⨆ i : ↥C.s, C.small i.val :=
    Finset.sup_le fun i hi ↦ le_iSup (fun j : ↥C.s ↦ C.small j.val) ⟨i,hi⟩
  exact top_unique (fun x _ ↦ l (C.covers (show terminal X x ∈ C.base from C.mem)))

namespace SteinPair

variable (P : SteinPair X)

def refinement : Refines P.large P.small :=
  ⟨id,fun i _ hx ↦ P.inside i (subset_closure hx)⟩

theorem large_covers : iSup P.large = ⊤ :=
  top_unique (P.covers ▸ iSup_mono (f := P.small) (g := P.large) (fun i ↦ P.refinement.le i))

theorem shrinking [CompactSpace X] : Shrinking P.large P.small P.refinement :=
  ⟨fun _ ↦ isClosed_closure.isCompact,P.inside⟩

end SteinPair

end ANNS.ChapterIII.SectionTopology.Cech
