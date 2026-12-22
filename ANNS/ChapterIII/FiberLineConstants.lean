module

public import ANNS.ChapterIII.FiberLineTorsion

/-! # ANNS III.2.205. Constants with their topology on the actual open total space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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
variable {P u} (t : Trivializes P u m) (hm : 0 < m)
open Topology

def const (P : HolBundle.Presentation B V 1) (A : Opens ℂ) : ℂ →ₗ[ℂ] Sections P A where
  toFun c := Scalar.make P.total (complex P) (domain P A) (fun _ => c)
    (fun _ _ => Atlas.good_const c)
  map_add' _ _ := ext P fun _ => rfl
  map_smul' _ _ := ext P fun _ => rfl

theorem const_apply (P : HolBundle.Presentation B V 1) (A : Opens ℂ) (c : ℂ)
    (y : domain P A) : values P A (const P A c) y = c := rfl

theorem nonempty [Nonempty X] (h : P.IsUnitaryFlat) (r : Radial A) :
    Nonempty ↥(domain P A) := by
  obtain ⟨a,p⟩ := represents h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨j,hj⟩ := P.cover x
  exact ⟨⟨_,(p.insert_mem 0 h r hj).mpr r.base.2⟩⟩

theorem const_embedding [Nonempty X] (h : P.IsUnitaryFlat) (r : Radial A) :
    let _ := compactOpen P A
    IsEmbedding (const P A) := by
  let _ := compactOpen P A
  obtain ⟨y⟩ := nonempty h r
  have k : Continuous (values P A) := continuous_induced_dom
  have d : Continuous (const P A) := by
    apply continuous_induced_rng.mpr
    let f := ContinuousLinearMap.toSpanSingleton ℂ (ContinuousMap.const ↥(domain P A) (1:ℂ))
    exact f.continuous.congr fun c => ContinuousMap.ext fun _ => mul_one c
  exact IsEmbedding.of_comp d ((ContinuousMap.evalCLM ℂ y).continuous.comp k)
    (show IsEmbedding (@id ℂ) from IsEmbedding.id)

variable [CompactSpace X] [ConnectedSpace X]

def constIso (h : P.IsUnitaryFlat) (r : Radial A) (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := compactOpen P A
    ℂ ≃L[ℂ] Sections P A := by
  let _ := compactOpen P A
  apply ofEmbedding (const P A) (const_embedding h r)
  intro s
  obtain ⟨c,hc⟩ := constant h r hn s
  exact ⟨c,ext P fun y => (hc y).symm⟩

theorem constIso_apply (h : P.IsUnitaryFlat) (r : Radial A) (hn : ¬ IsOfFinAddOrder (line P))
    (c : ℂ) (y : domain P A) :
    let _ := compactOpen P A
    values P A (constIso h r hn c) y = c := rfl

end ANNS.ChapterIII.FiberExpansion.Line

