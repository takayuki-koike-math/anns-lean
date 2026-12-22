module

public import ANNSUedaBridge.FormalCylinderCenter

/-! # ANNS IV.2.10. Open sets and restrictions on the support -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

theorem embed_open (U : Opens (E d)) (r : ℕ) : IsOpenEmbedding (embed U r) :=
  (center U r).isOpenEmbedding

theorem project_cont (U : Opens (E d)) (r : ℕ) : Continuous (project U r) :=
  (center U r).symm.continuous

def sliceOpen (V : Opens U) (r : ℕ) : Opens (Center U r) :=
  ⟨project U r ⁻¹' V,V.isOpen.preimage (project_cont U r)⟩

theorem mem_slice (x : U) : embed U r x ∈ sliceOpen V r ↔ x ∈ V := by
  change project U r (embed U r x) ∈ V ↔ _
  rw [left]

def up (r : ℕ) (z : V) : sliceOpen V r :=
  ⟨embed U r z.val,(mem_slice z.val).mpr z.property⟩

def down (r : ℕ) (p : sliceOpen V r) : V := ⟨project U r p.val,p.property⟩

theorem down_up (r : ℕ) (z : V) : down r (up r z) = z := Subtype.ext (left z.val)

theorem up_down (r : ℕ) (p : sliceOpen V r) : up r (down r p) = p := Subtype.ext (right p.val)

theorem up_surjective (V : Opens U) (r : ℕ) : Surjective (up (V:=V) r) :=
  fun p => ⟨down r p,up_down r p⟩

theorem up_open (V : Opens U) (r : ℕ) :
    IsOpenEmbedding (fun z : V => (up r z).val) :=
  (embed_open U r).comp V.isOpen.isOpenEmbedding_subtypeVal

theorem up_cont (V : Opens U) (r : ℕ) :
    Continuous (fun z : V => (up r z).val.val) :=
  continuous_subtypeVal.comp (up_open V r).continuous

def sliceMap (r : ℕ) (i : W ⟶ V) : sliceOpen W r ⟶ sliceOpen V r :=
  homOfLE fun _ h => i.le h

theorem slice_onto (U : Opens (E d)) (r : ℕ) : Surjective (fun V : Opens U => sliceOpen V r) := by
  intro P
  refine ⟨⟨embed U r ⁻¹' P,P.isOpen.preimage (embed_open U r).continuous⟩,?_⟩
  ext p
  change embed U r (project U r p) ∈ P ↔ p ∈ P
  rw [right]

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
