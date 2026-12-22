module

public import ANNS.ChapterIII.CechCountableNatural
public import ANNS.ChapterIII.BumpOpenLeray
public import ANNS.ChapterIII.FiberCountableStein

/-! # ANNS III.2.161, (218). Independence of every countable Leray presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying

variable (M)


open Oka.Stein FiberExpansion.UnionOne
attribute [local instance] OrderedCech.has_ext

theorem common_stein (u : iSup U = ⊤) (v : iSup V = ⊤) :
    ∃ P : SteinFamily (X:=X) ⊤,
      Nonempty (Refines U P.opens) ∧ Nonempty (Refines V P.opens) := by
  choose i hi using fun x : X =>
    Opens.mem_iSup.mp (show x ∈ iSup U by rw [u]; trivial)
  choose j hj using fun x : X =>
    Opens.mem_iSup.mp (show x ∈ iSup V by rw [v]; trivial)
  choose D sub mem st using fun x : X =>
    X.atlas x (U (i x) ⊓ V (j x)) ⟨hi x,hj x⟩
  obtain ⟨T,hT,e⟩ := isOpen_iUnion_countable (fun x => (D x : Set X)) (fun x => (D x).isOpen)
  let _ : Countable ↥T := hT.to_subtype
  have cov : iSup (fun t : T => D t.val) = ⊤ := by
    apply top_unique
    intro x _
    have k : x ∈ ⋃ t ∈ T, (D t : Set X) := by
      rw [e]
      exact Set.mem_iUnion.mpr ⟨x,mem x⟩
    obtain ⟨t,ht,h⟩ := Set.mem_iUnion₂.mp k
    exact Opens.mem_iSup.mpr ⟨⟨t,ht⟩,h⟩
  exact ⟨⟨T,fun t => D t.val,cov,fun t => st t.val⟩,
    ⟨⟨fun t => i t.val,fun t => (sub t.val).trans inf_le_left⟩⟩,
    ⟨⟨fun t => j t.val,fun t => (sub t.val).trans inf_le_right⟩⟩⟩

theorem leray_family (P : SteinFamily (X:=X) ⊤) : Leray (ab M) P.opens :=
  Bumping.leray (X:=X) (M:=M) Models.coherent P.stein P.covers

theorem independent [Countable ι] [Countable κ] (u : Leray (ab M) U)
    (v : Leray (ab M) V) (q : ℕ) :
    naturalTopology M u q = naturalTopology M v q := by
  obtain ⟨P,⟨r⟩,⟨s⟩⟩ := common_stein u.1 v.1
  exact common_leray M u q v (leray_family M P) r s

/-- An intrinsic topology on II.3.61, valid for noncompact and nonreduced X. -/
@[instance_reducible] def intrinsic (q : ℕ) : TopologicalSpace (derivedGroup M q) :=
  naturalTopology M (leray_family M (chosen (X:=X) ⊤)) q

theorem natural_eq [Countable ι] (u : Leray (ab M) U) (q : ℕ) :
    naturalTopology M u q = intrinsic M q :=
  independent M u _ q

theorem quotient_218 [Countable ι] (u : Leray (ab M) U) (q : ℕ) :
    let _ := intrinsic M q
    Topology.IsQuotientMap (toDerived M u q) := by
  rw [← natural_eq M u q]
  exact formula_218 M u q


end ANNS.ChapterIII.SectionTopology.Cech
