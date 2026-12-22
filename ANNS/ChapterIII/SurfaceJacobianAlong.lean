module

public import ANNS.ChapterIII.SurfaceJacobianRadical

/-! # ANNS III.2.71–72. Relative derivations and the coefficients of a complex local ring -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

/-- Coefficients are represented by complex constants modulo the maximal ideal. -/
def Coeff (α : ℂ →+* A) [IsLocalRing A] : Prop :=
  ∀ a : A, ∃ c : ℂ, a - α c ∈ maximalIdeal A

/-- A complex derivation with values in the target of a ring map. -/
structure AlongMap (α : ℂ →+* A) (f : A →+* B) (D : A → B) : Prop where
  const : ∀ c, D (α c) = 0
  add : ∀ a b, D (a+b) = D a + D b
  mul : ∀ a b, D (a*b) = f a * D b + f b * D a

namespace AlongMap

variable {D E : A → B}

theorem post (f : A →+* B) (d : FieldDer α) :
    AlongMap α f (fun a => f (d a)) := by
  constructor
  · intro c
    rw [d.constant,map_zero]
  · intro a b
    rw [d.add,map_add]
  · intro a b
    rw [d.mul,map_add,map_mul,map_mul]

theorem pre (d : FieldDer β) (e : ∀ c, f (α c) = β c) :
    AlongMap α f (fun a => d (f a)) := by
  constructor
  · intro c
    rw [e,d.constant]
  · intro a b
    rw [map_add,d.add]
  · intro a b
    rw [map_mul,d.mul]

theorem scale (h : AlongMap α f D) (s : B) :
    AlongMap α f (fun a => s * D a) := by
  constructor
  · intro c
    rw [h.const,mul_zero]
  · intro a b
    rw [h.add,mul_add]
  · intro a b
    rw [h.mul]
    ring

theorem sum (h : AlongMap α f D) (k : AlongMap α f E) :
    AlongMap α f (fun a => D a + E a) := by
  constructor
  · intro c
    rw [h.const,k.const,add_zero]
  · intro a b
    rw [h.add,k.add]
    ring
  · intro a b
    rw [h.mul,k.mul]
    ring

end AlongMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
