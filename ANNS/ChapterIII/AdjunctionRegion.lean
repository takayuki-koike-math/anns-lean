module

public import ANNS.ChapterIII.AdjunctionTangent

/-! # ANNS III.2.145 and Exercise III.3(i). Local transverse choices with holomorphic nonvanishing change factors -/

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
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

variable {a b F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

include c in
theorem exists_axis (p : Y) :
    ∃ w, conormal a F L s p p w ≠ 0 := by
  by_contra! hn
  exact c.simple p (ContinuousLinearMap.ext (fun w => hn w))

def axis (c : RegularZero (B:=B) a F L s) (p : Y) : H 2 := (exists_axis c p).choose

variable (b) in
def region (c : RegularZero (B:=B) a F L s) (p : Y) : Opens Y where
  carrier := {y | y ∈ window a b F L p ∧ conormal a F L s p y (axis c p) ≠ 0}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have he := (conormal_good c hy.1).clm_apply (good_const (axis c p))
    exact inter_mem ((window_open c b p).mem_nhds hy.1)
      (he.continuousAt.eventually_ne hy.2)

theorem here (b : B.Pure 1) (p : Y) : p ∈ region b c p :=
  ⟨window_mem a b F L p,(exists_axis c p).choose_spec⟩

theorem total (b : B.Pure 1) : iSup (region b c) = ⊤ :=
  top_unique fun y _ => Opens.mem_iSup.mpr ⟨y,here c b y⟩

variable (b) in
def correction (c : RegularZero (B:=B) a F L s) (p y : Y) : ℂ :=
  ratio (conormal a F L s p y) (tangent a b F p y) (axis c p)

theorem correction_formula (hy : y ∈ region b c p) (v : H 2) :
    area (tangent a b F p y) v = correction b c p y * conormal a F L s p y v :=
  ratio_apply (annihilates c hy.1 1) hy.2 v

theorem correction_ne (hy : y ∈ region b c p) : correction b c p y ≠ 0 :=
  ratio_ne (annihilates c hy.1 1) hy.2 (tangent_ne c hy.1)

theorem correction_good (hy : y ∈ region b c p) : B.Good (correction b c p) y := by
  have hj := good_pi.mp (tangent_good c hy.1)
  have hk := (conormal_good c hy.1).clm_apply (good_const (axis c p))
  have han : B.Good (fun z => area (tangent a b F p z) (axis c p)) y :=
    AnalyticAt.sub (AnalyticAt.mul (hj 0) analyticAt_const)
      (AnalyticAt.mul (hj 1) analyticAt_const)
  apply AnalyticAt.div han hk
  change conormal a F L s p ((B.chart y).e.symm ((B.chart y).e y)) (axis c p) ≠ 0
  rw [(B.chart y).e.left_inv (B.mem y)]
  exact hy.2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction