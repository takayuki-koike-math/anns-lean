module

public import ANNS.ChapterIII.SinglePrimeDivisor
public import ANNS.ChapterIII.StrictComponent
public import ANNS.ChapterIII.StrictAnalytic
public import ANNS.ChapterIII.NoPrimeAtPoints
public import ANNS.ChapterIII.WeilTotalTransform
public import ANNS.ChapterIII.CrossingDivisor

/-! # ANNS III.2.70. The strict transform of a prime divisor is a prime divisor, with the correct underlying set. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback


open Principal

theorem single_effective (P : Weil.Component R) : Weil.Effective (single P) := by
  intro Q
  rw [single_apply]
  split <;> norm_num

theorem single_support (P : Weil.Component R) : Weil.support (single P) = P.val := by
  ext z
  constructor
  · rintro ⟨Q,hq,hz⟩
    by_cases e : Q = P
    · exact e ▸ hz
    exact (hq (ite_eq_right e)).elim
  exact fun hz ↦ ⟨P,by simp [single_apply],hz⟩

variable (h : IsComplexManifold R) (k : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

include h k f s in
theorem strict_prime (P : Weil.Component R) : Weil.IsPrimeDivisor T (strict φ A P.val) := by
  have he := transform_effective h k (f.full k) (single_effective P)
  have hc := (Crossings.component_iff k he (A := strict φ A P.val)).mp
  rw [transform_support h k (f.full k) (single_effective P),single_support] at hc
  obtain ⟨Q,_,eq⟩ := hc (f.strict_component k P.property.1 P.property.2.1 (s P))
  exact eq ▸ Q.property

def liftPrime (P : Weil.Component R) : Weil.Component T :=
  ⟨strict φ A P.val,strict_prime h k f s P⟩

theorem lift_image (P : Weil.Component R) :
    φ.val.base '' (liftPrime h k f s P).val = P.val :=
  f.strict_image P.property.1 P.property.2.1 (s P)

theorem lift_injective : Function.Injective (liftPrime h k f s) := by
  intro P Q he
  apply Subtype.ext
  exact (lift_image h k f s P).symm.trans ((congrArg (fun Z : Weil.Component T ↦
    φ.val.base '' Z.val) he).trans (lift_image h k f s Q))

def Exceptional (φ : T ⟶ R) (A : Set R.space) (Q : Weil.Component T) : Prop :=
  Q.val ⊆ φ.val.base ⁻¹' A

theorem lift_nonexceptional (P : Weil.Component R) :
    ¬ Exceptional φ A (liftPrime h k f s P) :=
  fun he ↦ s P ((lift_image h k f s P).ge.trans (image_subset_iff.mpr he))

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
