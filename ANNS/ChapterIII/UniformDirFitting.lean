module

public import ANNS.ChapterIII.UniformDirContribution
public import ANNS.ChapterIII.UniformExterior
public import ANNS.ChapterIII.DirichletProbeCut

/-! # ANNS III.2.176. Modifying a dipole by a compact gradient approximation fixed near the pole. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


namespace Dipole

variable (P : Dipole D p)

open Pole Planar


/-- A real test function fitting the dipole correction (up to a constant) on the
compact cap, including its rim. -/
structure Fitting (P : Dipole D p) (E : Exterior D.b p P.map) where
  v : X → ℝ
  a : ℝ
  test : D.Test v
  agrees : ∀ x ∈ E.L,v =ᶠ[𝓝 x] fun y => P.correction y+a

namespace Fitting

variable {P : Dipole D p} {E : Exterior D.b p P.map}
  (H : Fitting P E) (Q : Probe)


def model : X → ℝ := P.principal + H.v - fun _ => H.a

theorem smooth (h : x ≠ p) : D.C H.model x :=
  (P.source.smooth x h).re.add (H.test.smooth x) |>.sub (C.const D _)

theorem exact_of (h : H.v =ᶠ[𝓝 x] fun y => P.correction y + H.a) :
    H.model =ᶠ[𝓝 x] P.real := by
  filter_upwards [h] with y hy
  change P.principal y + H.v y - H.a = P.principal y + P.correction y
  rw [hy]
  ring

theorem at_sheet (h : x ∈ E.B.s) : H.model x = P.real x :=
  (H.exact_of (H.agrees x (E.subset h))).eq_of_nhds

theorem difference (h : x ≠ p) :
    D.grad H.model x = D.grad P.real x + D.grad (H.v-P.correction) x := by
  have hs := (P.source.smooth x h).re
  have hv := H.test.smooth x
  change D.grad (P.principal + H.v - fun _ => H.a) x =
    D.grad (P.principal + P.correction) x + _
  rw [grad_sub (hs.add hv) (C.const D _),D.grad_const,sub_zero,grad_add hs hv,
    grad_add hs (P.smooth x),grad_sub hv (P.smooth x)]
  ring

abbrev offset := Q.G (-H.a)
abbrev exterior := Q.first E.R (H.offset Q)
abbrev finite := Q.G ∘ H.model - fun _ => H.offset Q

def testFunction (x : X) : ℝ :=
  if x = p then 0 else if x ∈ E.B.s then H.exterior Q (P.map x) else H.finite Q x

theorem at_pole :
    H.testFunction Q =ᶠ[𝓝 p] 0 := by
  filter_upwards [E.nhds,P.pole.near (|E.R|+2)] with x hx h
  unfold testFunction
  split
  · rfl
  · next he => rw [ite_eq_left (hx he),exterior,Q.first_zero _ _ (h he)]; rfl

theorem outer_eq (h : x ∈ E.B.s) :
    H.testFunction Q =ᶠ[𝓝 x] H.exterior Q ∘ P.map := by
  filter_upwards [E.B.isOpen.mem_nhds h] with y hy
  have hn : y ≠ p := fun hy' => E.B.finite (mem_of_eq_of_mem hy'.symm hy)
  rw [testFunction,ite_eq_right hn,ite_eq_left hy]
  rfl

end Fitting

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
