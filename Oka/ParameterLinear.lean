module

public import Oka.ParameterSequence
public import Oka.ParameterSupport
public import Oka.PointSupportExact
public import Oka.FibreSupportCohomology

/-! The complex-linear base change map to ordinary sheaf cohomology, with its obstruction map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)
open Cartan Serre
variable [T1Space Y] (a : Atlas A) (b : Atlas B) (hp : ZeroOnlyAt D z p)
variable (c : ℂ →+* Coeff S ⊤) (h : Regular u M z)


abbrev leftTerm := modBy D (image u M q) z
abbrev rightTerm := ann D (image u M (q+1)) z

include a b hp in
theorem exact_sections :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := sectionsModule c (image u (fibre u M z) q)
    let _ := sectionsModule c (rightTerm u M z q)
    ShortLinear (sectionMap c (comparison u M z q))
      (sectionMap c (obstruction u M z q h)) :=
  PointSupported.exact c (shortExact u M z q h)
    (at_mod z b hp _) (over_direct u.σ (over z u a hp M) q) (at_ann z b hp _)

def baseChange :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    Sec (leftTerm u M z q) ⊤ →ₗ[ℂ] (under (fibre u M z)).H q := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (image u (fibre u M z) q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (fibreEquiv u.σ (over z u a hp M) c q).toLinearMap.comp
    (sectionMap c (comparison u M z q))

def boundary :
    let _ := sectionsModule c (rightTerm u M z q)
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    (under (fibre u M z)).H q →ₗ[ℂ] Sec (rightTerm u M z q) ⊤ := by
  let _ := sectionsModule c (image u (fibre u M z) q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (sectionMap c (obstruction u M z q h)).comp
    (fibreEquiv u.σ (over z u a hp M) c q).symm.toLinearMap

include b in
theorem exact_linear :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := sectionsModule c (rightTerm u M z q)
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    ShortLinear (baseChange u M z q a hp c) (boundary u M z q a hp c h) := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (image u (fibre u M z) q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (exact_sections u M z q a b hp c h).transport (fibreEquiv u.σ (over z u a hp M) c q)

include b h in
theorem baseChange_iff :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    Function.Bijective (baseChange u M z q a hp c) ↔ Mono (times D (image u M (q+1)) z) := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (exact_linear u M z q a b hp c h).bijective_iff.trans
    ((at_ann z b hp _).zero_iff.symm.trans (zero_kernel_iff _))

end Oka.Grauert.Parameter
