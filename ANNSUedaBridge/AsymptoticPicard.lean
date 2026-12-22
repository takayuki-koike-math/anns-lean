module

public import ANNSUedaBridge.AsymptoticGerm

/-! # ANNS IV.6.14. Exponentiating the explicit class of (245) gives one bundle trivial formally and at every order. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open Sharp
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable [ConnectedSpace X] (g : Good P.U)
variable {a : Edges P.U Torus} (p : Represents P a)

omit [ConnectedSpace X] in
theorem exponential_witness (x : Germ P) (hne : x ≠ 0) (hx : x ∈ closure ({0} : Set (Germ P))) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let L := Exp (center_compact P) (Multiplicative.ofAdd (cohomology P b h l x))
    L ≠ 1 ∧ rho (center V) L = 1 := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  obtain ⟨n,f⟩ := transport P b h l x hne hx
  exact formal_witness (center_compact P) (Center.reduced_finiteHZero (reduced P b)
    (center_compact P)) _ f n

include g in
theorem asymptotically_zero (hn : ¬ IsOfFinAddOrder (line P)) (he : alpha P h = 0) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    ∃ t : Critical (adjust a 0) ⊤ 0,
      ∃ F : AnalyticPicard.Atlas (center V),
        (⟦F⟧ : Picard (center V)) =
          Exp (center_compact P) (Multiplicative.ofAdd (cohomology P b h l (class245 P h p t))) ∧
        ¬ F.line.TrivialNear (center V) ∧ F.line.formalClass F.covers = 1 ∧
          ∀ n,F.line.JetTrivial (center V) n := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  obtain ⟨t,n,f⟩ := exists245 P h g p hn he
  obtain ⟨ne,eq⟩ := exponential_witness P b h l (class245 P h p t) n f
  obtain ⟨F,hF⟩ := Quotient.exists_rep
    (Exp (center_compact P) (Multiplicative.ofAdd (cohomology P b h l (class245 P h p t))))
  rw [← hF] at ne eq
  refine ⟨t,F,hF,fun ht => ne (F.class_eq_one.mpr ht),eq,?_⟩
  exact (ANNS.ChapterIV.SmoothCurve.Line.trivial_of_finite F.covers
    (Center.reduced_finiteHZero (reduced P b) (center_compact P))).mpr eq

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
