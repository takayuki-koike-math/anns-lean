module

public import ANNS.ChapterIII.LineEulerCharacteristic

/-! # ANNS III.2, (197). The one-dimensional quotient in the actual derived long exact sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

attribute [local instance] ANNS.ChapterII.sections_additive
variable (R) {S : ShortComplex (Mod R)} (hs : S.ShortExact)
    {M : Mod R}

def SkyscraperSize (M : Mod R) : Prop :=
  Scalar.finite R.scalar ((sections R).obj M) ∧
  Scalar.dim R.scalar ((sections R).obj M) = 1 ∧
  TopCat.Sheaf.IsFlasque ((Underlying.forgetAb (structureSheaf R)).obj M)

theorem vanish_first (hq : SkyscraperSize R M) : IsZero ((first R).obj M) := by
  let _ := hq.2.2
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => (Underlying.compare M 1).injective ?_⟩
  exact (Underlying.flasque_zero _ 0 _).trans (Underlying.flasque_zero _ 0 _).symm

include hs in
theorem jumps (ha : FinitePair R S.X₁) (hb : FinitePair R S.X₂)
    (hc : SkyscraperSize R S.X₃) : chi R S.X₂ = chi R S.X₁ + 1 := by
  obtain ⟨hm,hfg,hgi,hij⟩ := proposition_3_47_iii_zero (sections R) hs
  have hj := (proposition_3_47_iii (sections R) hs 1).1.epi (vanish_first R hc)
  have e := Scalar.euler R.scalar hm hfg hgi hij hj hb.1 hc.1 ha.2
  rw [hc.2.1, Nat.cast_one] at e
  exact e

theorem size (e :
    let _ := Scalar.scalars R.scalar ((sections R).obj M)
    ((sections R).obj M) ≃ₗ[ℂ] ℂ)
    (hv : TopCat.Sheaf.IsFlasque ((Underlying.forgetAb (structureSheaf R)).obj M)) :
    SkyscraperSize R M := by
  let _ := Scalar.scalars R.scalar ((sections R).obj M)
  exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans (Module.finrank_self ℂ),hv⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex