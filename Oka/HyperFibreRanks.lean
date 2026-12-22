module

public import Oka.HyperFibreSequence
public import Oka.HyperPageProfile
public import Oka.HyperQuadrantMorse
public import Oka.CohomologyRowInducedRank
public import Oka.CohomologyRowExact

/-! Proper support of each term yields finite-dimensional second pages and abutments over every point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (l : ℤ) (y : Y)
open Hyper.Numeric Hyper.Pages
variable [K.obj.IsStrictlyGE l] (t : ProperTerms f K.obj)

def fibreSize (n : ℤ) : ℕ := Module.finrank ℂ ↥(fibreGroup f K y n)

variable {f K}

theorem entry_finite {ι : Type} {c : ComplexShape ι}
    {J : HomologicalComplex (SheafOfModules.{0} X.R) c}
    (e : ProperTerms f J) (r : ι) (q : ℕ) :
    FiniteAt (𝟭 (ModuleCat.{0} ℂ)) (fibreEntry f J q y r) := e.finite_homology y r q

theorem entry_size {ι : Type} {c : ComplexShape ι}
    (f : X ⟶ Y) (J : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (r : ι) (q : ℕ) :
    size (𝟭 (ModuleCat.{0} ℂ)) (fibreEntry f J q y r) = profile f J y r q := rfl

theorem entry_zero {ι : Type} {c : ComplexShape ι}
    {J : HomologicalComplex (SheafOfModules.{0} X.R) c}
    (e : ProperTerms f J) (r : ι) (q : ℕ) (h : profile f J y r q = 0) :
    IsZero (fibreEntry f J q y r) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ((e.zero_iff r q y).mp h)

theorem second_size (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (p : ℤ) (q : ℕ) :
    size (𝟭 (ModuleCat.{0} ℂ)) (((fibreSequence f K l y).page 2).X (p,q)) =
      profile f K.obj y (p+l) q :=
  (size_iso _ (fibreSecond f K l y p q)).trans (entry_size y f K.obj _ _)

include t

theorem fibre_second_finite (x : ℤ × ℤ) :
    FiniteAt (𝟭 (ModuleCat.{0} ℂ)) (((fibreSequence f K l y).page 2).X x) :=
  quadrant_finite _ _ (fibre_quadrant f K l y)
    (fun p q => (Numeric.stable _).of_iso (fibreSecond f K l y p q) (entry_finite y t _ _)) x

theorem fibre_confined : Confined (fibreSequence f K l y) (visible (profile f K.obj y) l) := by
  intro p q h
  rcases lt_or_ge q 0 with v|v
  · exact fibre_quadrant f K l y _ _ (.inr v)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le v
  exact (entry_zero y t (p+l) q (not_ne_iff.mp (by simpa [visible] using h))).of_iso
    (fibreSecond f K l y p q)

theorem fibre_group_finite (n : ℤ) : FiniteDimensional ℂ ↥(fibreGroup f K y (n+l)) :=
  let c := fibreLimit f K l y n
  (Numeric.stable (𝟭 (ModuleCat.{0} ℂ))).of_iso c.terminal.symm
    ((Numeric.stable _).stages c (fibre_second_finite l y t) _)
end Oka.Grauert.AnalyticSpace.Cohomology
