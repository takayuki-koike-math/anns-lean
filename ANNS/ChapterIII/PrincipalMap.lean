module

public import ANNS.ChapterIII.WeilCartier

/-! # ANNS III.2.64. The divisor homomorphism, its kernel and its criterion for having no poles -/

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

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

open Fractions
open scoped nonZeroDivisors

/-- The domain may itself be any open submanifold. -/
def divisor (h : IsComplexManifold R) (f : (M R ⊤)ˣ) : Weil.Divisor R :=
  Cartier.toWeil h (Cartier.principal R ⊤ f)

def IsPrincipal (h : IsComplexManifold R) (D : Weil.Divisor R) : Prop :=
  ∃ f, divisor h f = D

def Pole (D : Weil.Divisor R) (P : PrimeSet R) (m : ℕ) : Prop :=
  0 < m ∧ D.val P = -(m : ℤ)

theorem divisor_mul (h : IsComplexManifold R) (f g : (M R ⊤)ˣ) :
    divisor h (f*g) = divisor h f + divisor h g := by
  rw [divisor,map_mul,Cartier.toWeil_mul];rfl

theorem divisor_div (h : IsComplexManifold R) (f g : (M R ⊤)ˣ) :
    divisor h (f/g) = divisor h f - divisor h g := by
  rw [divisor,map_div,Cartier.toWeil_div];rfl

def hom (h : IsComplexManifold R) : (M R ⊤)ˣ →* Multiplicative (Weil.Divisor R) where
  toFun f := Multiplicative.ofAdd (divisor h f)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    rw [divisor,map_one,Cartier.toWeil_one]
  map_mul' f g := congrArg Multiplicative.ofAdd (divisor_mul h f g)

theorem divisor_eq (h : IsComplexManifold R) (f g : (M R ⊤)ˣ) :
    divisor h f = divisor h g ↔ f/g ∈ (holUnits R ⊤).range :=
  (Cartier.toWeil_injective h).eq_iff.trans (Cartier.principal_eq_iff f g)

theorem divisor_zero (h : IsComplexManifold R) (f : (M R ⊤)ˣ) :
    divisor h f = 0 ↔ ∃! a : (Sections R.space ⊤)ˣ, holUnits R ⊤ a = f := by
  have e : divisor h f = 0 ↔ f ∈ (holUnits R ⊤).range := by
    rw [← Cartier.kernel,MonoidHom.mem_ker,divisor,← Cartier.toWeil_one h,
      (Cartier.toWeil_injective h).eq_iff]
  rw [e]
  exact ⟨fun ⟨a,ha⟩ ↦ ⟨a,ha,fun b hb ↦ holUnits_injective _ _ (hb.trans ha.symm)⟩,
    fun he ↦ he.exists⟩

theorem kernel (h : IsComplexManifold R) : (hom h).ker = (holUnits R ⊤).range := by
  apply Subgroup.ext
  intro f
  change divisor h f = 0 ↔ _
  rw [divisor_zero]
  exact ⟨fun he ↦ he.exists,fun ⟨a,ha⟩ ↦ ⟨a,ha,fun b hb ↦ holUnits_injective _ _ (hb.trans ha.symm)⟩⟩

theorem no_poles (h : IsComplexManifold R) (f : (M R ⊤)ˣ) :
    Weil.Effective (divisor h f) ↔ Holomorphic f.val :=
  (Cartier.effective_compare h _).symm.trans (Cartier.principal_effective_iff f)

theorem exists_pole (h : IsComplexManifold R) (f : (M R ⊤)ˣ) :
    ¬ Holomorphic f.val ↔ ∃ P m, Pole (divisor h f) P m := by
  rw [← no_poles h,Weil.Effective,not_forall]
  apply exists_congr
  intro P
  unfold Pole
  constructor
  · intro hn
    exact ⟨(-(divisor h f).val P).toNat,by omega⟩
  rintro ⟨m,hm,he⟩
  omega

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
