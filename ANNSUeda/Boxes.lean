module

public import ANNSUeda.LinearComparison

/-! # ANNS IV.8.13. Product charts with a chosen transverse coordinate. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

open Ueda.Extension

theorem box_at (hs : Smooth C) (S : Cover C J Ω) (j : J) (x : X) (hx : x ∈ C ∩ S.domain j) :
    ∃ P : RegularProductChart C, x ∈ P.center ∧ P.domain ⊆ S.domain j ∧
      EqOn P.normalCoordinate (S.coord j) P.domain := by
  obtain ⟨v⟩ := Background.regularCurveGeneratorDerivative_of_analytic
    Background.planeHolomorphicAnalytic_proved C _ (S.isOpen j) (S.coord j)
    (S.holomorphic j) x hx (hs x hx.1) (S.generates j x hx)
  exact v.exists_productChart C (fun _ => S.zero_iff j) hx.1

/-- Each chart maps its domain biholomorphically onto a product of disks.
The second coordinate is literally the specified defining function. -/
structure Boxes (S : Cover C J Ω) (L : Type) where
  chart : L → RegularProductChart C
  index : L → J
  sub : ∀ i, (chart i).domain ⊆ S.domain (index i)
  coordinate : ∀ i, EqOn (chart i).normalCoordinate (S.coord (index i)) (chart i).domain
  covers : C ⊆ ⋃ i,(chart i).domain

theorem boxes (hs : Smooth C) (hc : IsCompact C) (S : Cover C J Ω) :
    ∃ t : Finset C, Nonempty (Boxes S ↥t) := by
  classical
  choose i hi using fun x : C => mem_iUnion.mp (S.covers x.property)
  choose P hp hsub hcoord using fun x : C => box_at hs S (i x) x ⟨x.property,hi x⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x => (P x).domain) (fun x => (P x).domain_open)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,(hp ⟨x,h⟩).2⟩)
  refine ⟨t,⟨⟨fun j => P j.val,fun j => i j.val,fun j => hsub j.val,fun j => hcoord j.val,?_⟩⟩⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hj,e⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,e⟩

namespace Boxes
variable {S : Cover C J Ω} (F : Boxes S L)

def region : Set X := ⋃ i,(F.chart i).domain
theorem isOpen : IsOpen F.region := isOpen_iUnion (fun i => (F.chart i).domain_open)
theorem inside : F.region ⊆ Ω :=
  iUnion_subset fun i => (F.sub i).trans (S.subordinate _)

def plaque (i : L) (t : ℂ) : Set X :=
  {x | x ∈ (F.chart i).domain ∧ (F.chart i).normalCoordinate x = t}

def samePlaque (x y : X) : Prop :=
  ∃ i t, x ∈ F.plaque i t ∧ y ∈ F.plaque i t

def leaf (x : X) : Set X := {y | Relation.EqvGen F.samePlaque x y}

end Boxes

end
end ANNS.ChapterIV.SmoothCurve
