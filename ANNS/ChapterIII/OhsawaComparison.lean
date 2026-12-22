module

public import ANNS.ChapterIII.OhsawaSectionSystem

/-! # ANNS III.2.194. Comparison of the direct limit of sections with the linear model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3880000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.Tangent ComplexGeometry.AnalyticGeometry
open Descent.Frame (sec)
variable {L : HolBundle.Object A 1} (σ : Global L) (b : A.Pure n)

def component (i : ℕ) : source b L i →+ Limit σ b n :=
  (includeStage σ b n i).toAddMonoidHom.comp (asForm b L i).toAddMonoidHom

theorem component_compat (i j : ℕ) (k : i ≤ j) (s : source b L i) :
    component σ b j (transition σ b i j k s) = component σ b i s := by
  change includeStage σ b n j (asForm b L j _) = includeStage σ b n i (asForm b L i s)
  rw [transition_form]
  exact Module.DirectLimit.of_f (G:=stage L n) (f:=advance σ b n)

def compareLimit : SectionLimit σ b →+ Limit σ b n :=
  AddCommGroup.DirectLimit.lift (fun i => ↥(source b L i)) (transition σ b) (Limit σ b n)
    (component σ b) (component_compat σ b)

theorem compare_compute (i : ℕ) (s : source b L i) :
    compareLimit σ b (includeSection σ b i s) = includeStage σ b n i (asForm b L i s) :=
  AddCommGroup.DirectLimit.lift_of (G:=fun i => ↥(source b L i)) (f:=transition σ b)
    (Limit σ b n) (component σ b) (component_compat σ b) i s

theorem compare_surjective : Surjective (compareLimit σ b) := by
  intro z
  obtain ⟨i,u,rfl⟩ := Module.DirectLimit.exists_of (G:=stage L n) (f:=advance σ b n) z
  obtain ⟨s,rfl⟩ := (asForm b L i).surjective u
  exact ⟨_,compare_compute σ b i s⟩

theorem compare_injective : Injective (compareLimit σ b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i s =>
    change compareLimit σ b (includeSection σ b i s) = 0 → includeSection σ b i s = 0
    rw [compare_compute]
    intro h
    obtain ⟨j,k,q⟩ := Module.DirectLimit.of.zero_exact (G:=stage L n) (f:=advance σ b n) h
    have l : transition σ b i j k s = 0 := by
      apply (asForm b L j).injective
      rw [transition_form,map_zero]
      exact q
    rw [← include_transition σ b k s,l,map_zero]

def sectionEquiv : SectionLimit σ b ≃+ Limit σ b n :=
  AddEquiv.ofBijective (compareLimit σ b) ⟨compare_injective σ b,compare_surjective σ b⟩

end ANNS.ChapterIII.Ohsawa
