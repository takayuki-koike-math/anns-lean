module

public import ANNS.ChapterIII.OhsawaCanonicalSections

/-! # ANNS III.2.194. Multiplication by a section on the twisted canonical sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000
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

def transition (i j : ℕ) (k : i ≤ j) : source b L i →+ source b L j :=
  (asForm b L j).symm.toAddMonoidHom.comp
    ((advance σ b n i j k).toAddMonoidHom.comp (asForm b L i).toAddMonoidHom)

theorem transition_form {i j : ℕ} (k : i ≤ j) (s : source b L i) :
    asForm b L j (transition σ b i j k s) = advance σ b n i j k (asForm b L i s) :=
  AddEquiv.apply_symm_apply _ _

theorem transition_read (F : L.data.Frame U) (i : ℕ) (s : source b L i)
    (C : Chart X) (a : A.Admits C) (hx : x ∈ C.e.source) (hu : x ∈ U) :
    readForm (powerFrame F (i+1))
      (onOpen U (asForm b L (i+1) (transition σ b i (i+1) (Nat.le_succ i) s)).val) C a x =
    evalFrame L F x σ •
      readForm (powerFrame F i) (onOpen U (asForm b L i s).val) C a x := by
  rw [transition_form,advance_one]
  exact step_read F σ b n i _ C a hx hu

instance sectionDirected :
    DirectedSystem (fun i => ↥(source b L i)) (fun i j k => ⇑(transition σ b i j k)) where
  map_self i x := by
    apply (asForm b L i).injective
    rw [transition_form,advance_self]
    rfl
  map_map i j k h l x := by
    apply (asForm b L i).injective
    rw [transition_form,transition_form,transition_form,advance_trans σ b n h l]
    rfl

abbrev SectionLimit := AddCommGroup.DirectLimit (fun i => ↥(source b L i)) (transition σ b)

def includeSection (i : ℕ) : source b L i →+ SectionLimit σ b :=
  AddCommGroup.DirectLimit.of (fun i => ↥(source b L i)) (transition σ b) i

theorem include_transition {i j : ℕ} (k : i ≤ j) (s : source b L i) :
    includeSection σ b j (transition σ b i j k s) = includeSection σ b i s :=
  AddCommGroup.DirectLimit.of_f (G:=fun i => ↥(source b L i)) (f:=transition σ b) k s

end ANNS.ChapterIII.Ohsawa


