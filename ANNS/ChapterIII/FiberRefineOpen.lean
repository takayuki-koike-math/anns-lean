module

public import ANNS.ChapterIII.FiberOpenSum
public import ANNS.ChapterIII.FiberClassRefine

/-! # ANNS III.2, equation (218). Quotient comparison by an open map of Fréchet spaces. -/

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

variable {Y : Type} [TopologicalSpace Y]

theorem refine_continuous [Countable I] [Countable J] (r : Cech.Refines U V)
    (e : iSup U = W) (f : iSup V = W) (s : Surjective (classMap (X := X) M e))
    (k : atOpen (X := X) M W 1 → Y)
    (c : Continuous (k ∘ classMap (X := X) M e)) :
    Continuous (k ∘ classMap (X := X) M f) := by
  let _ := atOpenScalars (X := X) M W 1
  let : CompleteSpace (cycles (X := X) M U) :=
    (Cech.outgoing (X := X) M U 1).isClosed_ker.completeSpace_coe
  let : CompleteSpace (cycles (X := X) M V) :=
    (Cech.outgoing (X := X) M V 1).isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup (cycles (X := X) M U) :=
    (Cech.outgoing (X := X) M U 1).ker.toAddSubgroup.isUniformAddGroup
  let : IsUniformAddGroup (cycles (X := X) M V) :=
    (Cech.outgoing (X := X) M V 1).ker.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ (cycles (X := X) M U) := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (cycles (X := X) M V) := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology (cycles (X := X) M U) :=
    Topology.IsInducing.firstCountableTopology
      (f := (Cech.outgoing (X := X) M U 1).ker.subtype) .subtypeVal
  let : FirstCountableTopology (cycles (X := X) M V) :=
    Topology.IsInducing.firstCountableTopology
      (f := (Cech.outgoing (X := X) M V 1).ker.subtype) .subtypeVal
  apply transfer _ _ (onto_sum (X := X) M r e f s)
  · exact c.congr fun z => congrArg k (classMap_refine (X := X) M r e f z).symm
  intro z y
  apply congrArg k
  rw [map_add,classMap_delta,add_zero]

def common (U : I → Opens X) (V : J → Opens X) : I × J → Opens X :=
  fun p => U p.1 ⊓ V p.2

def left (U : I → Opens X) (V : J → Opens X) : Cech.Refines U (common (X := X) U V) :=
  ⟨Prod.fst,fun _ => inf_le_left⟩

def right (U : I → Opens X) (V : J → Opens X) : Cech.Refines V (common (X := X) U V) :=
  ⟨Prod.snd,fun _ => inf_le_right⟩

theorem common_covers (e : iSup U = W) (f : iSup V = Z) (d : W ≤ Z) :
    iSup (common (X := X) U V) = W := by
  apply le_antisymm
  · exact (union_le (left (X := X) U V)).trans_eq e
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (e.symm ▸ hx)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (f.symm ▸ d hx)
  exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩

theorem transfer_continuous [Countable I] [Countable J]
    (e : iSup U = W) (f : iSup V = Z) (d : W ≤ Z)
    (s : Surjective (classMap (X := X) M e))
    (k : atOpen (X := X) M W 1 → Y)
    (c : Continuous (k ∘ classMap (X := X) M e)) :
    Continuous (k ∘ restrictDerived (X := X) M d 1 ∘ classMap (X := X) M f) := by
  let g := common_covers (X := X) e f d
  have p := refine_continuous (X := X) M (left (X := X) U V) e g s k c
  exact (p.comp (pullZ (X := X) M (right (X := X) U V)).continuous).congr fun z =>
    congrArg k (classMap_pull (X := X) M _ f g d z).symm

end ANNS.ChapterIII.FiberExpansion.UnionOne



