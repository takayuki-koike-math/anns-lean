module

public import ANNS.ChapterIII.FiberVanishing

/-! # ANNS III.2.206. Coefficients of a Čech-represented H¹ class and their behavior under restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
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

def Represented (P : HolBundle.Presentation B V 1) (A : Opens ℂ) (c : HOne P A) : Prop :=
  ∃ t : Cochain P A 1, ∃ k, fromCochain P t k = c

def ByFormula (c : HOne P A) (F : P.I → P.I → X → ℂ → ℂ) : Prop :=
  ∃ f : Overlap.Cocycle B (adjust a u) A F, firstClass P u h r p f = c

variable {c : HOne P A}

theorem exists_formula (w : Represented P A c) :
    ∃ F, ByFormula P u h r p c F := by
  obtain ⟨t,k,rfl⟩ := w
  refine ⟨_,local_cocycle P u h r p k,?_⟩
  apply (fromCochain_eq P _ _ _ _).mpr
  refine ⟨0,?_⟩
  change differential P A 0 0 = writeOne P u h r p (pairwise P u h r p t) - t
  rw [write_local,sub_self,map_zero]

def coefficient (w : Represented P A c) (n : ℤ) : target P u p n :=
  coeffClass P u r p (exists_formula P u h r p w).choose_spec.choose n

theorem coefficient_apply (w : Represented P A c)
    (f : Overlap.Cocycle B (adjust a u) A F) (e : firstClass P u h r p f = c) (n : ℤ) :
    coefficient P u h r p w n = coeffClass P u r p f n :=
  independent P u h r p _ f
    ((exists_formula P u h r p w).choose_spec.choose_spec.trans e.symm) n

theorem restrict_represented (d : D ≤ A) (w : Represented P A c) :
    Represented P D (restrictOne P d c) := by
  obtain ⟨t,k,rfl⟩ := w
  refine ⟨pull (Scalar.ab P.total (complex P)).obj (subpatch P d) 1 t,?_,?_⟩
  · unfold differential Scalar.differential
    rw [d_pull]
    exact (congrArg (pull (Scalar.ab P.total (complex P)).obj (subpatch P d) 2) k).trans (map_zero _)
  · exact (fromCochain_restrict P t k d _ rfl).symm

theorem coefficient_restriction (q : Radial D) (d : D ≤ A) (w : Represented P A c) (n : ℤ) :
    coefficient P u h q p (restrict_represented P d w) n = coefficient P u h r p w n := by
  obtain ⟨F,f,e⟩ := exists_formula P u h r p w
  rw [coefficient_apply P u h r p w f e n]
  refine (coefficient_apply P u h q p _ (f.restrict d) ?_ n).trans
    (coeff_restrict P u r p f q d n)
  rw [← e,first_restrict P u h r p f q d]

def CoefficientZero (w : Represented P A c) : Prop := ∀ n : ℤ, coefficient P u h r p w n = 0

theorem vanishing_criterion [CompactSpace X] [ConnectedSpace X]
    (hn : ¬ IsOfFinAddOrder (line P)) (w : Represented P A c)
    (q : Radial D) (b : Overlap.Inside A D (alpha P h)) :
    restrictOne P b.1 c = 0 ↔ CoefficientZero P u h r p w := by
  obtain ⟨F,f,e⟩ := exists_formula P u h r p w
  refine (congrArg (fun z => restrictOne P b.1 z = 0) e.symm).to_iff.trans
    ((vanishes_iff P u h r p hn f q b).trans ?_)
  exact forall_congr' fun n => by rw [coefficient_apply P u h r p w f e n]

end ANNS.ChapterIII.FiberExpansion.Line

