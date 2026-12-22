module

public import ANNS.ChapterIII.FiberPullSplitting
public import ANNS.ChapterIII.FiberCycleContinuous

/-! # ANNS III.2.209. Multiplication by varying holomorphic functions is continuous already on Čech cycles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (y y' : BaseCycles P) (g g' : Sections P A) (c : ℂ)

abbrev edgePatch (A : Opens ℂ) (i j : P.I) := ↥(patch P A i ⊓ patch P A j)

def edgeToBase (A : Opens ℂ) (i j : P.I) : C(edgePatch P A i j,↥(P.U i ⊓ P.U j)) :=
  ⟨fun z => ⟨z.val.proj,z.property.1.2,z.property.2.2⟩,
    ((continuous_iff_continuousAt.mpr fun z => (P.projection z).1).comp
      continuous_subtypeVal).subtype_mk _⟩

def edgeToDomain (A : Opens ℂ) (i j : P.I) : C(edgePatch P A i j,↥(domain P A)) :=
  ⟨fun z => ⟨z.val,z.property.1.1⟩,continuous_subtypeVal.subtype_mk _⟩

theorem edge_product (i j : P.I) :
    Scalar.edgeFunction P.total (complex P) (cupCycle P y g).val i j =
      (Scalar.edgeFunction B (baseSpace (B := B)) y.val i j).comp (edgeToBase P A i j) *
        (values P A g).comp (edgeToDomain P A i j) := by
  apply ContinuousMap.ext
  intro x
  refine (read_cup P y g i j x).trans ?_
  unfold entry
  rw [Scalar.entry_eq B _ y x.property.1.2 x.property.2.2]
  rfl

theorem cup_continuous (A : Opens ℂ) :
    let _ := compactOpen P A
    let _ := cycleTopology P A
    Continuous (cupCycle P y (A := A)) := by
  let _ := compactOpen P A
  let _ := cycleTopology P A
  have f : Continuous (values P A) := continuous_induced_dom
  apply Scalar.cycle_continuous P.total (complex P)
  intro i j
  let : T2Space (Total V) := (complex P).hausdorff
  let : LocallyCompactSpace (Total V) := P.total.locallyCompact
  let : LocallyCompactSpace (edgePatch P A i j) :=
    (patch P A i ⊓ patch P A j).isOpen.locallyCompactSpace
  let b := (Scalar.edgeFunction B (baseSpace (B := B)) y.val i j).comp (edgeToBase P A i j)
  have c : Continuous (fun t : Sections P A => b * (values P A t).comp (edgeToDomain P A i j)) :=
    continuous_const.mul ((ContinuousMap.continuous_precomp _).comp f)
  exact c.congr fun t => (edge_product P y t i j).symm

theorem cup_derived_continuous [Countable P.I] (A : Opens ℂ) (x₀ : BaseOne B) :
    let _ := compactOpen P A
    let _ := oneTopology P A
    Continuous (cup P l A x₀) := by
  let _ := compactOpen P A
  let _ := cycleTopology P A
  let _ := oneTopology P A
  obtain ⟨v,rfl⟩ := base_surjective P l x₀
  exact ((project_continuous P A).comp (cup_continuous P v A)).congr
    fun g => (cup_apply P l v g).symm

end ANNS.ChapterIII.FiberExpansion.Line


