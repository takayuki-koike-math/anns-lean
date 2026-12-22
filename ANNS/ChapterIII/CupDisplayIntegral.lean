module

public import ANNS.ChapterIII.CupChartChange
public import ANNS.ChapterIII.ChernProductDescent

/-! # ANNS III.2, (202)–(203). Chart-independent integration on small smooth simplices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : Type} [TopologicalSpace M] {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

def Fits (s : ModelSpace p → M) (U : Opens M) := MapsTo s (simplex p) U

/-- Smoothness in charts containing the entire simplex. -/
def InCharts (A : Atlas M) (s : ModelSpace p → M) : Prop :=
  ∀ a : Chart M,A.Admits a → MapsTo s (simplex p) a.e.source →
    Near (a.e ∘ s) a.e.target

theorem InCharts.display (h : InCharts A s) (a : P.Display) (ha : Fits s a.base) :
    Near (a.e ∘ s) a.domain := by
  have t := h a.chart a.admitted (fun _ hx => a.source (ha hx))
  exact Near.shrink (Ω:=⟨a.e.target,a.e.open_target⟩) t (fun _ hx => a.to_domain (ha hx))

def inChart (s : ModelSpace p → M) (a : P.Inside U) (η : P.BaseForm U) : ℂ :=
  localIntegral (a.val.e ∘ s) (η.val a)

theorem chart_subset (h : InCharts A s) (a b : P.Inside U)
    (ha : Fits s a.val.base) (t : a.val.base ≤ b.val.base) (η : P.BaseForm U) :
    inChart s a η = inChart s b η := by
  unfold inChart
  rw [η.change a.val b.val a.property b.property t]
  rw [localIntegral_pull (h.display _ ha)]
  apply localIntegral_eqOn
  intro x hx
  exact congrArg b.val.e (a.val.e.left_inv (a.val.source (ha hx)))

theorem chart_eq (h : InCharts A s) (a b : P.Inside U)
    (ha : Fits s a.val.base) (hb : Fits s b.val.base) (η : P.BaseForm U) :
    inChart s a η = inChart s b η := by
  let c : P.Inside U := ⟨a.val.cut b.val.base,(a.val.cut_le _).trans a.property⟩
  have e : Fits s c.val.base := fun _ hx => ⟨ha hx,hb hx⟩
  exact (chart_subset h c a e (a.val.cut_le _) η).symm.trans
    (chart_subset h c b e (a.val.cut_in _) η)

def period (s : ModelSpace p → M) (η : P.BaseForm U) : ℂ :=
  if h : ∃ a : P.Inside U,Fits s a.val.base then inChart s h.choose η else 0

theorem period_eq (h : InCharts A s) (a : P.Inside U)
    (ha : Fits s a.val.base) (η : P.BaseForm U) :
    period s η = inChart s a η := by
  have e : ∃ c : P.Inside U,Fits s c.val.base := ⟨a,ha⟩
  rw [period,dite_eq_left e]
  exact chart_eq h e.choose a e.choose_spec ha η

end ANNS.ChapterIII.IntersectionCup
