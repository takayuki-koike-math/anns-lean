module

public import ANNSUedaBridge.FormalIVAmbientSign
public import ANNSUedaBridge.FormalIVOpenClosedGerm
public import ANNS.ChapterIII.QuotientPatch

/-! # ANNS IV.2.14. Semianalyticity in a local closed presentation -/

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

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open ComplexTangent Along Branches
variable {A B : Set R.space}

/-- The ambient subset in a local closed presentation. -/
def drawn (P : QuotientPatch R x) (A : Set R.space) : Set (H P.dim) :=
  Subtype.val '' (P.ideal.j '' (P.i.val.base ⁻¹' A))

/-- An ambient real analytic sign description in some local closed presentation.
Only the set germ at x enters this condition. -/
def SemianalyticAt (R : LocRingSpC) (K : Set R.space) (x : R.space) : Prop :=
  ∃ P : QuotientPatch R x, SignsAt (drawn P K) P.center.val.val

theorem drawn_analytic (P : QuotientPatch R x) (a : Analytic R x (setGerm R x A)) :
    SignsAt (drawn P A) P.center.val.val := by
  have e : Analytic R (P.i.val.base P.center) (setGerm R (P.i.val.base P.center) A) := by
    rw [P.atCenter]
    exact a
  have b := Analytic.preimage (x := P.center) P.i e
  exact model_signs (closed_analytic P.ideal P.coherent.1 b)

theorem analytic_semi (h : IsComplexSpace R) (a : Analytic R x (setGerm R x A)) :
    SemianalyticAt R A x :=
  ⟨h.patch x,drawn_analytic _ a⟩

theorem drawn_diff (P : QuotientPatch R x) :
    drawn P (A \ B) = drawn P A \ drawn P B := by
  have b : Injective P.ideal.j := Subtype.val_injective
  rw [drawn,drawn,drawn,preimage_sdiff,image_sdiff b,image_sdiff Subtype.val_injective]

end Frisch

end ANNS.ChapterIV.SteinLimit
