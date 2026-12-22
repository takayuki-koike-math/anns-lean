module

public import ANNS.ChapterIII.AtlasCurrentData

/-! # ANNS III.2.100. The exact local integrability hypothesis depends only on the current and the map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

variable {P Q : Data B} {D : Opens Y}

def inverse (hF : A.Regular B F) (D : Opens Y) : Opens X :=
  ⟨F ⁻¹' (D : Set Y),D.isOpen.preimage hF.continuous⟩

def Admissible (F : X → Y) (P : Data B) : Prop :=
  ∀ p : Y, NontrivialComponents (F ⁻¹' (P.domain p : Set Y)) (P.function p ∘ F)

theorem comp_psh (hF : A.Regular B F) (P : Data B) (p : Y) :
    A.PshOn (P.function p ∘ F) (inverse hF (P.domain p)) :=
  (P.valid p).psh.comp (fun x _ ↦ hF x) (fun _ hx ↦ hx)

theorem Admissible.valid (hp : Admissible F P) (hF : A.Regular B F) (p : Y) :
    Valid A (inverse hF (P.domain p)) (P.function p ∘ F) :=
  (valid_iff (comp_psh hF P p)).mpr (hp p)

theorem Admissible.transfer (hp : Admissible F P) (hF : A.Regular B F)
    (he : Equivalent P Q) : Admissible F Q := by
  intro q
  apply (valid_iff (comp_psh hF Q q)).mp
  refine ⟨comp_psh hF Q q,?_⟩
  intro x hx
  rw [_root_.mem_closure_iff]
  intro W ho hw
  let p := F x
  let U := inverse hF (P.domain p)
  let V := inverse hF (Q.domain q)
  have hx' : x ∈ U := P.center p
  obtain ⟨z,⟨hz,hp',hq⟩,hf⟩ := _root_.mem_closure_iff.mp ((hp.valid hF p).dense hx') _
    (ho.inter (U.isOpen.inter V.isOpen)) ⟨hw,hx',hx⟩
  exact ⟨z,hz,(he.on_overlap p q (F z) hp' hq).finite_iff.mp hf⟩

theorem admissible_iff (hF : A.Regular B F) (he : P.toGlobal = Q.toGlobal) :
    Admissible F P ↔ Admissible F Q :=
  ⟨fun h ↦ h.transfer hF (global_eq.mp he),fun h ↦ h.transfer hF (global_eq.mp he.symm)⟩

def compose (hF : A.Regular B F) (P : Data B) (hp : Admissible F P) : Data A where
  domain x := inverse hF (P.domain (F x))
  center x := P.center (F x)
  function x := P.function (F x) ∘ F
  valid x := hp.valid hF (F x)
  compat p q z hz hz' := (P.compat (F p) (F q) (F z) hz hz').comp hF

theorem compose_eq (hF : A.Regular B F) (hp : Admissible F P) (hq : Admissible F Q)
    (he : P.toGlobal = Q.toGlobal) :
    (compose hF P hp).toGlobal = (compose hF Q hq).toGlobal :=
  global_eq.mpr fun x ↦ (global_eq.mp he (F x)).comp hF

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
