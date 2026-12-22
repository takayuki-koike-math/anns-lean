module

public import ANNS.ChapterIII.CoherentCechKernel

/-! # III.2.173. Identification with the Čech groups and restriction maps used in Chapter II -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1840000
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

open OrderedCech.Comparison

variable (M U)

abbrev classMap (q : ℕ) : Cycles M U q →ₗ[ℂ] Classes M U q :=
  (boundaries M U q).range.mkQ

def toOrdered (q : ℕ) : Classes M U q →+ Hc (ab M) U q :=
  QuotientAddGroup.lift (boundaries M U q).range.toAddSubgroup (toClass M U q)
    (fun a ha ↦ (toClass_zero M U q a).mpr ha)

theorem toOrdered_apply (q : ℕ) (a : Cycles M U q) :
    toOrdered M U q (classMap M U q a) = toClass M U q a := rfl

def ordered (q : ℕ) : Classes M U q ≃+ Hc (ab M) U q :=
  AddEquiv.ofBijective (toOrdered M U q) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨a,rfl⟩ := (boundaries M U q).range.mkQ_surjective z
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((toClass_zero M U q a).mp hz)
    · intro z
      obtain ⟨a,rfl⟩ := toClass_onto M U q z
      exact ⟨classMap M U q a,rfl⟩)

theorem ordered_class (q : ℕ) (a : Cycles M U q) :
    ordered M U q (classMap M U q a) = cl (F := ab M) (U := U) a.val a.property := rfl

variable {U}

theorem natural (r : Refines U V) (q : ℕ) (z : Classes M U q) :
    ordered M V q (onClasses M r q z) = onH (ab M).obj r q (ordered M U q z) := by
  obtain ⟨a,rfl⟩ := (boundaries M U q).range.mkQ_surjective z
  exact (cl_pull (F := ab M) r a.val a.property).symm

theorem onto_iff (r : Refines U V) (q : ℕ) :
    Function.Surjective (onClasses M r q) ↔ Function.Surjective (onH (ab M).obj r q) := by
  constructor
  · intro h y
    obtain ⟨b,rfl⟩ := (ordered M V q).surjective y
    obtain ⟨a,rfl⟩ := h b
    exact ⟨ordered M U q a,(natural M r q a).symm⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (ordered M V q y)
    obtain ⟨a,rfl⟩ := (ordered M U q).surjective x
    exact ⟨a,(ordered M V q).injective ((natural M r q a).trans hx)⟩

theorem shrinking [Finite ι] [Finite κ] (r : Refines U V) (h : Shrinking U V r) (q : ℕ)
    (s : Function.Surjective (onH (ab M).obj r q)) :
    FiniteDimensional ℂ (Classes M V q) ∧ T2Space (Classes M V q) ∧
      IsClosed ((boundaries M V q).range : Set (Cycles M V q)) :=
  diagram_finiteDimensional_hausdorff _ _ (zero_composite M U q) _ _ (zero_composite M V q)
    _ _ _ (lower_square M r q) (square M r q) ((onto_iff M r q).mpr s)
    (compact_restriction M h q)

variable (U)

abbrev classTopology (q : ℕ) : TopologicalSpace (Classes M U q) := inferInstance
abbrev classScalars (q : ℕ) : Module ℂ (Classes M U q) := inferInstance
abbrev closedBoundaries (q : ℕ) : Prop :=
  IsClosed ((boundaries M U q).range : Set (Cycles M U q))

end ANNS.ChapterIII.SectionTopology.Cech

