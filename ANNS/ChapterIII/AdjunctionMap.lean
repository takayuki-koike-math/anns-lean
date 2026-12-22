module

public import ANNS.ChapterIII.AdjunctionArea
public import ANNS.ChapterIII.ImmersionTangent

/-! # ANNS III.2.145 and Exercise III.3(i). The differential of the inclusion in moving holomorphic frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable {m n : ℕ} (a : A.Pure n) (b : B.Pure m) (F : Y → X)
    {p p' y : Y} {q q' x : X}

abbrev localChart (a : A.Pure n) (p : X) : Chart X := ⟨n,a.coord p⟩

def mapD (p : Y) (q : X) (y : Y) : H m →L[ℂ] H n :=
  (localChart b p).deriv (localChart a q) F y

theorem mapD_at (y : Y) : mapD a b F y (F y) y = b.derivative a F y := rfl

theorem mapD_good (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) : B.Good (mapD a b F p q) y :=
  (good_chart (b.admitted p) hp).postcomp
    ((coordinates (b.admitted p) (a.admitted q) hp hq).mp (f y)).2.fderiv

theorem mapD_injective (f : B.Immersion A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) : Injective (mapD a b F p q y) :=
  (immersionAt_iff (f y).1 (b.admitted p) (a.admitted q) hp hq).mp (f y)

theorem mapD_change (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hp' : y ∈ (b.coord p').source)
    (hq' : F y ∈ (a.coord q').source) (v : H m) :
    a.velocity q q' (F y) (mapD a b F p q y v) =
      mapD a b F p' q' y (b.velocity p p' y v) := by
  have hj := (coordinates (b.admitted p) (a.admitted q) hp hq).mp (f y)
  have hk := (coordinates (b.admitted p') (a.admitted q') hp' hq').mp (f y)
  have he := (coordinates (a.admitted q) (a.admitted q') hq hq').mp (A.identity (F y))
  have hd := (coordinates (b.admitted p) (b.admitted p') hp hp').mp (B.identity y)
  have e₁ := Chart.deriv_comp he hj hp hq
  have e₂ := Chart.deriv_comp hk hd hp hp'
  exact DFunLike.congr_fun (e₁.symm.trans e₂) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction