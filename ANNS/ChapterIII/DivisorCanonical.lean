module

public import ANNS.ChapterIII.DivisorTransition
public import ANNS.ChapterIII.MeromorphicModule

/-! # ANNS III.2.65. Canonical meromorphic section, holomorphicity, and equation (165) -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open RankDescent
open ANNS.ChapterII.Ringed.Descent.Frame (sec resM resR)

/-- Multiplication by the local equation gives meromorphic coordinates for O(D). -/
def readMeromorphic (_hf : Defines D f) : M R U ≃ₗ[M R U] M R U where
  toFun a := a * f.val
  map_add' a b := add_mul a b _
  map_smul' a b := mul_assoc a b _
  invFun a := a * (f⁻¹).val
  left_inv a := by simp only [mul_assoc,Units.mul_inv,mul_one]
  right_inv a := by simp only [mul_assoc,Units.inv_mul,mul_one]

theorem read_regular (hf : Defines D f) (a : O D U) :
    readMeromorphic hf a.val = incl R U (coord hf a) := (coord_mul hf _).symm

theorem read_change {q : (M R V)ˣ} (hf : Defines D f) (hq : Defines D q)
    (i : W ≤ U) (j : W ≤ V) (a : M R W) :
    readMeromorphic (hf.res i) a =
      incl R W (Eqn.change hf hq i j).val * readMeromorphic (hq.res j) a := by
  have h := congrArg Units.val (Eqn.ratio hf hq i j)
  change a * (resUnit i f).val = (holUnits R W (Eqn.change hf hq i j)).val * (a * (resUnit j q).val)
  rw [h,mul_left_comm,← Units.val_mul,div_mul_cancel]

def sigma (_D : Divisor R) : sec (meromorphic R) ⊤ := (1 : M R ⊤)

theorem formula_165 (hf : Defines D f) :
    readMeromorphic hf (res le_top (sigma D)) = f.val := one_mul _

def canonical (hD : Effective D) : O D ⊤ := ⟨sigma D,allows_one.mpr hD⟩

theorem canonical_iff (D : Divisor R) :
    (∃ s : O D ⊤, s.val = sigma D) ↔ Effective D :=
  by
    constructor
    · rintro ⟨s,hs⟩
      apply allows_one.mp
      change Allows D (sigma D)
      rw [← hs]
      exact s.property
    exact fun hD ↦ ⟨canonical hD,rfl⟩

theorem canonical_coordinate (hD : Effective D) (hf : Defines D f) :
    incl R U (coord hf (cutO D le_top (canonical hD))) = f.val :=
  (coord_mul hf _).trans (one_mul _)

theorem canonical_expansion (hD : Effective D) {a : Sections R.space U}
    (ha : Regular R a) (hf : Defines D (liftUnit ha)) :
    cutO D le_top (canonical hD) = a • frame hf := by
  have hc : coord hf (cutO D le_top (canonical hD)) = a :=
    incl_injective R U (canonical_coordinate hD hf)
  exact ((coord hf).eq_symm_apply.mpr hc)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
