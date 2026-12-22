module

public import ANNS.ChapterIII.FiberLimitClass
public import ANNS.ChapterIII.BumpLeray

/-! # ANNS III.2. Countable Stein covers of an arbitrary open subset of a complex space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]

structure SteinFamily (W : Opens X) where
  Key : Type
  [small : Countable Key]
  opens : Key → Opens X
  covers : iSup opens = W
  stein : ∀ j, SteinOpen X.A (opens j)

attribute [instance] SteinFamily.small

theorem countable_stein (W : Opens X) : Nonempty (SteinFamily (X := X) W) := by
  choose D inside mem good using fun x : W => X.atlas x.val W x.property
  obtain ⟨T,hT,e⟩ := isOpen_iUnion_countable (fun x => (D x : Set X)) (fun x => (D x).isOpen)
  let _ : Countable ↥T := hT.to_subtype
  refine ⟨⟨T,fun i => D i.val,?_,fun i => good i.val⟩⟩
  apply le_antisymm
  · exact iSup_le fun i => inside i.val
  intro x hx
  have k : x ∈ ⋃ i ∈ T, (D i : Set X) := by
    rw [e]
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp k
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,h⟩

def chosen (W : Opens X) : SteinFamily (X := X) W := (countable_stein (X := X) W).some

theorem SteinFamily.leray (P : SteinFamily (X := X) W) :
    OnUnion (sheaf (X := X) M) P.opens :=
  on_union (X := X) (M := M) Cech.Models.coherent P.stein

end ANNS.ChapterIII.FiberExpansion.UnionOne

