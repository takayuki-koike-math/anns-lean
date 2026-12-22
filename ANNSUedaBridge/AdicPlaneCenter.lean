module

public import ANNSUedaBridge.AdicPlaneTranslate

/-! # ANNS IV.2.20. The actual center and sections pulled back to the z axis by its coordinate -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

abbrev Y := J.support

def axis (z : ℂ) : Y := ⟨point z,(support _).mpr rfl⟩

theorem vertical (y : Y) : (y.val : E).2 = 0 :=
  (support _).mp y.property

theorem retract (y : Y) : axis (y.val : E).1 = y :=
  Subtype.ext (Prod.ext rfl (vertical y).symm)

def identify : ℂ ≃ₜ Y where
  toFun := axis
  invFun y := (y.val : E).1
  left_inv _ := rfl
  right_inv := retract
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_subtypeVal.fst

def traceOpen (A : Opens ℂ) : Opens Y := ⟨identify.symm ⁻¹' (A : Set ℂ),A.isOpen.preimage identify.symm.continuous⟩

theorem traceOpen_mono (e : A ≤ B) : traceOpen A ≤ traceOpen B := fun _ h => e h

abbrev Sec (A : Opens ℂ) := Model.Sec J (traceOpen A)

def inc (z : A) : traceOpen A := ⟨axis z,z.property⟩

def atJet (s : Sec A) (z : A) : Jets z := s.val (inc z)

theorem sec_ext {s t : Sec A} (e : ∀ z, atJet s z = atJet t z) : s = t := by
  apply Subtype.ext
  funext p
  let q : A := ⟨identify.symm p.val,p.property⟩
  have h : inc q = p := Subtype.ext (retract p.val)
  rw [← h]
  exact e q

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
