module

public import ANNS.ChapterIII.PicardExponentialComparison
public import ANNS.ChapterII.GeometricPicContinuous

/-! # ANNS III.2.137. Integral first Chern class and the Picard group in (193) -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

open Descent
open Potentials.FlatLines (comparison)
variable (h : IsComplexSpace R)

abbrev Classes (R : LocRingSpC) := Pic R.space.toRingedSpace
abbrev Z (R : LocRingSpC) := GX R.space.toTopCat ℤ

def picIso (R : LocRingSpC) : Classes R ≃+ Hs (hol R) 1 :=
  (remark_3_104 _).trans (comparison (R:=R) (hol R))

def c1 : Classes R →+ Hs (Z R) 2 :=
  (connectingS (formula_192 h) 1).comp (picIso R).toAddMonoidHom

def Pic0 : AddSubgroup (Classes R) := (c1 h).ker

theorem definition_2_137 (L : Classes R) : L ∈ Pic0 h ↔ c1 h L = 0 := Iff.rfl

def toPic : Hs (O R) 1 →+ Classes R :=
  (picIso R).symm.toAddMonoidHom.comp (Sheaf.H.map (exponential h) 1)

theorem picIso_toPic (x : Hs (O R) 1) :
    picIso R (toPic h x) = Sheaf.H.map (exponential h) 1 x :=
  AddEquiv.apply_symm_apply _ _

def integralPeriods (R : LocRingSpC) := Sheaf.H.map (integers R) 1
def periodGroup (R : LocRingSpC) := (integralPeriods R).range

private theorem composite_zero {S : ShortComplex AddCommGrpCat.{0}}
    (_ : S.Exact) (x : S.X₁) : S.g (S.f x) = 0 := ConcreteCategory.congr_hom S.zero x

theorem toPic_iff (x : Hs (O R) 1) :
    toPic h x = 0 ↔ ∃ y,integralPeriods R y = x := by
  rw [← (picIso R).injective.eq_iff,picIso_toPic,map_zero]
  constructor
  · intro hx
    exact Sheaf.H.longSequence_exact₂ (formula_192 h) x hx
  rintro ⟨y,rfl⟩
  exact composite_zero (Sheaf.H.longSequence_exact₂' (formula_192 h) 1) y

theorem c1_zero (x : Hs (O R) 1) : c1 h (toPic h x) = 0 := by
  change connectingS (formula_192 h) 1 (picIso R _) = _
  rw [picIso_toPic]
  exact connectingS_zero (formula_192 h) x

theorem c1_iff (L : Classes R) : c1 h L = 0 ↔ ∃ x,toPic h x = L := by
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := connectingS_kernel (formula_192 h) (picIso R L) hz
    exact ⟨y,(picIso R).injective ((picIso_toPic h y).trans hy)⟩
  rintro ⟨x,rfl⟩
  exact c1_zero h x

theorem obstruction_iff (a : Hs (Z R) 2) :
    Sheaf.H.map (integers R) 2 a = 0 ↔ ∃ L,c1 h L = a := by
  constructor
  · intro ha
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (formula_192 h) a ha (n₀:=1) rfl
    refine ⟨(picIso R).symm y,?_⟩
    change connectingS (formula_192 h) 1 (picIso R _) = _
    rw [AddEquiv.apply_symm_apply]
    exact hy
  rintro ⟨L,rfl⟩
  exact composite_zero (Sheaf.H.longSequence_exact₁' (formula_192 h) 1 2 rfl) (picIso R L)

theorem formula_193 :
    Function.Exact (integralPeriods R) (toPic h) ∧ Function.Exact (toPic h) (c1 h) ∧
      Function.Exact (c1 h) (Sheaf.H.map (integers R) 2) :=
  ⟨toPic_iff h,c1_iff h,obstruction_iff h⟩

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
