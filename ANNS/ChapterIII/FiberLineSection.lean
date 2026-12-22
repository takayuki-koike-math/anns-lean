module

public import ANNS.ChapterIII.FiberScalarSections
public import ANNS.ChapterIII.FiberLineChart

/-! # ANNS III.2.205. Restricting actual sections of the structure sheaf to the unitary frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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
variable {m : ℕ}

theorem complex : IsComplexSpace P.total.object := example_2_31_i P.manifold

abbrev Sections (A : Opens ℂ) := Scalar.O P.total (complex P) (domain P A)

abbrev compactOpen (A : Opens ℂ) : TopologicalSpace (Sections P A) :=
  Scalar.compact P.total (complex P) (domain P A)

def values (A : Opens ℂ) : Sections P A →ₗ[ℂ] C(↥(domain P A),ℂ) :=
  Scalar.functions P.total (complex P) (domain P A)

theorem ext {s t : Sections P A} (e : ∀ x, values P A s x = values P A t x) : s = t :=
  Scalar.ext P.total (complex P) e

def localFamily (s : Sections P A) (i : P.I) (x : X) (w : ℂ) :=
  Scalar.extend P.total (complex P) s (insert P u i x w)

theorem localFamily_eval (s : Sections P A) (e : insert P u i x w ∈ domain P A) :
    localFamily P u s i x w = values P A s ⟨_,e⟩ :=
  Scalar.extend_eq P.total (complex P) s ⟨_,e⟩

variable {P}
include h r

theorem Represents.family (p : Represents P a) (s : Sections P A) :
    Section B (adjust a u) A (localFamily P u s) := by
  constructor
  · intro i
    apply to_product P u (i := i) le_rfl
    intro x hx w hw
    exact Scalar.good P.total (complex P) s ((p.insert_mem u h r hx).mpr hw)
  intro i j x hi hj w _
  unfold localFamily
  rw [p.insert_change u h hi hj]

omit h r in
theorem insert_value (P : HolBundle.Presentation B V 1) (u : P.I → Torus) {i : P.I} (s : Sections P A)
    (y : domain P A) (hi : y.val.proj ∈ P.U i) :
    localFamily P u s i y.val.proj (coord P u i y) = values P A s y := by
  unfold localFamily
  rw [insert_coord P u hi]
  exact Scalar.extend_eq P.total (complex P) s y

variable [CompactSpace X] [ConnectedSpace X]

theorem constant (hn : ¬ IsOfFinAddOrder (line P)) (s : Sections P A) :
    ∃ c : ℂ, ∀ y, values P A s y = c := by
  obtain ⟨a,p⟩ := represents h
  have k : ¬ IsOfFinAddOrder (classOf (cover P) (adjust a 0) (adjust_closed p.closed 0)) := by
    rw [← addOrderOf_eq_zero_iff,adjust_class (cover P) p.closed,p.order]
    exact addOrderOf_eq_zero_iff.mpr hn
  obtain ⟨c,hc⟩ := (p.family 0 h r s).nontorsion r (cover P) (adjust_closed p.closed 0) k
  refine ⟨c,fun y => ?_⟩
  obtain ⟨i,hi⟩ := P.cover y.val.proj
  rw [← insert_value P 0 s y hi]
  exact hc i _ hi _ ((p.mem 0 h r hi).mp y.property)

end ANNS.ChapterIII.FiberExpansion.Line
