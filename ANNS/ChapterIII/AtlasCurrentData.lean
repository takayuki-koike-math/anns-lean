module

public import ANNS.ChapterIII.TransportAtlasCurrents

/-! # ANNS III.2.100. Global currents given by local potentials, and equality tested on any atlas -/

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

structure Data (A : Atlas X) where
  domain : X → Opens X
  center : ∀ x,x ∈ domain x
  function : X → X → WithBot ℝ
  valid : ∀ x,Valid A (domain x) (function x)
  compat : ∀ p q z,z ∈ domain p → z ∈ domain q → SameAt A z (function p) (function q)

variable {P Q R : Data A}

def Equivalent (P Q : Data A) := ∀ x,SameAt A x (P.function x) (Q.function x)

theorem Equivalent.symm (h : Equivalent P Q) : Equivalent Q P := fun x ↦ (h x).symm

theorem Equivalent.trans (h : Equivalent P Q) (h' : Equivalent Q R) : Equivalent P R :=
  fun x ↦ (h x).trans (h' x)

theorem Equivalent.on_overlap (h : Equivalent P Q) (p q z : X)
    (hp : z ∈ P.domain p) (hq : z ∈ Q.domain q) :
    SameAt A z (P.function p) (Q.function q) :=
  (P.compat p z z hp (P.center z)).trans ((h z).trans (Q.compat z q z (Q.center z) hq))

def relation (A : Atlas X) : Setoid (Data A) :=
  ⟨Equivalent,⟨fun _ x ↦ SameAt.refl _ x _,Equivalent.symm,Equivalent.trans⟩⟩

abbrev Global (A : Atlas X) := Quotient (relation A)

def Data.toGlobal (P : Data A) : Global A := Quotient.mk (relation A) P

theorem global_eq : P.toGlobal = Q.toGlobal ↔ Equivalent P Q :=
  ⟨Quotient.exact,fun h ↦ Quot.sound h⟩

theorem global_eq_iff :
    P.toGlobal = Q.toGlobal ↔ ∀ p q : X,∀ a : Chart X,A.Admits a →
      localCurrent a (P.domain p ⊓ Q.domain q) (P.function p) =
      localCurrent a (P.domain p ⊓ Q.domain q) (Q.function q) := by
  rw [global_eq]
  have hi (p q : X) := currents_iff
    ((P.valid p).mono (inf_le_left (b := Q.domain q))) ((Q.valid q).mono inf_le_right)
  constructor
  · exact fun h p q ↦ (hi p q).mpr fun z hz ↦ h.on_overlap p q z hz.1 hz.2
  exact fun h x ↦ (hi x x).mp (h x x) x ⟨P.center x,Q.center x⟩

theorem Data.glued (P : Data A) (p q : X) (ha : A.Admits a) :
    PotentialCurrent.restrict (region_le a (inf_le_left (a := P.domain p) (b := P.domain q)))
      (localCurrent a (P.domain p) (P.function p)) =
    PotentialCurrent.restrict (region_le a inf_le_right)
      (localCurrent a (P.domain q) (P.function q)) :=
  overlap (P.valid p) (P.valid q) ha (P.compat p q)

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
