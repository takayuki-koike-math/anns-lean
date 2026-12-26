module

public import ANNSUedaBridge.JetRestrictionStage

/-! # ANNS IV.2.27, IV.2.30. Finite Stein representatives cofinal among all neighborhoods -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


/-- A finite Stein cover of an open neighborhood of the center. -/
structure ChartFamily (h : IsComplexSpace R) (J : DefiningIdeal R) where
  index : Type
  finite : Finite index
  sets : index → Opens R.space
  data : Panels h J sets

attribute [instance] ChartFamily.finite

variable {h : IsComplexSpace R}

/-- Every family of opens containing the center has a finite Stein
refinement there. This also applies to an empty center. -/
theorem refine_center (h : IsComplexSpace R) (k : IsCompact J.support)
    (u : J.support ⊆ (iSup U : Opens R.space)) :
    ∃ D : ChartFamily h J, Nonempty (Refinement (X:=R.space.toTopCat) U D.sets) := by
  choose i hi using fun x : J.support => Opens.mem_iSup.mp (u x.property)
  choose W l w s using fun x : J.support => basis h (hi x)
  obtain ⟨t,d⟩ := k.elim_finite_subcover (fun x => (W x : Set R.space))
    (fun x => (W x).isOpen) (fun x b => mem_iUnion.mpr ⟨⟨x,b⟩,w ⟨x,b⟩⟩)
  have v : J.support ⊆ (iSup (fun x : t => W x.val) : Opens R.space) := by
    intro x b
    obtain ⟨y,y',a⟩ := mem_iUnion₂.mp (d b)
    exact Opens.mem_iSup.mpr ⟨⟨y,y'⟩,a⟩
  exact ⟨⟨t,inferInstance,fun x => W x.val,⟨v,fun x => s x.val⟩⟩,
    ⟨⟨fun x => i x.val,fun x => l x.val⟩⟩⟩

theorem family_inside (h : IsComplexSpace R) (k : IsCompact J.support)
    (W : Opens R.space) (a : J.support ⊆ W) :
    ∃ D : ChartFamily h J, iSup D.sets ≤ W := by
  obtain ⟨D,⟨r⟩⟩ := refine_center (U:=fun _ : Unit => W) h k
    (fun _ b => Opens.mem_iSup.mpr ⟨(),a b⟩)
  exact ⟨D,iSup_le fun i => r.le i⟩

abbrev stageGroup (m : Coherent M) (q : ℕ) (D : ChartFamily h J) :=
  CoherentCech.Classes h m D.sets q

abbrev stageScalar (m : Coherent M) (q : ℕ) (D : ChartFamily h J) :
    Module ℂ (stageGroup m q D) := CoherentCech.scalars h m D.sets q

abbrev stageTopology (m : Coherent M) (q : ℕ) (D : ChartFamily h J) :
    TopologicalSpace (stageGroup m q D) := CoherentCech.topology h m D.sets q

attribute [local instance] stageScalar stageTopology

theorem stageAdd (m : Coherent M) (q : ℕ) (D : ChartFamily h J) :
    IsTopologicalAddGroup (stageGroup m q D) :=
  classes_group h m D.sets q

def stageMap (m : Coherent M) (q : ℕ) (D : ChartFamily h J) :
    stageGroup m q D →ₗ[ℂ] onCenter J M q := leg D.data m q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
