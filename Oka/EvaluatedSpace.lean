module

public import Oka.EvaluatedChart
public import Oka.SteinChartAtlas
public import Oka.RingedChartNil
public import Oka.RingedChartCoherence
public import Oka.RingedChartPresentation
public import Oka.AnalyticSpaceOpenImmersion

/-! Recovering a possibly nonreduced analytic space from an evaluated sheaf with a covering by local analytic models. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {e : Evaluated S} {c : ℂ →+* Coeff S ⊤} {P : Opens Y}

def Covered (e : Evaluated S) (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ y : Y, ∃ (K : AnalyticSpace) (f : TopCat.of K ⟶ TopCat.of Y)
    (σ : Ringed.Arrow K.R S f), Compatible K.T e σ ∧
      (∀ z : ℂ, pull σ ⊤ (c z) = K.scalars z) ∧ y ∈ range f

namespace Covered
variable (h : Covered e c)
include h

theorem comm (a b : Coeff S P) : a * b = b * a := by
  apply GermFamily.germ_ext
  rintro ⟨y,hy⟩
  obtain ⟨K,f,σ,k,_,x,rfl⟩ := h y
  obtain ⟨Q,i,t,l⟩ := k.near hy
  rw [← StalkRing.restrict S i t,← StalkRing.restrict S i t]
  apply congrArg (germ S t)
  apply (k.sections Q l).injective
  rw [map_mul,map_mul,map_mul,map_mul,K.T.comm]

theorem atlas [LocallyCompactSpace Y] : Atlas e.functions := by
  apply atlas_of_charts
  intro y
  obtain ⟨K,f,σ,k,_,p⟩ := h y
  exact ⟨K,_,K.A,f,K.atlas,k.chart,p⟩

theorem coherent : Coherent S (SheafOfModules.unit S) := by
  apply Ringed.OpenChart.coherent
  intro y
  obtain ⟨K,f,σ,k,_,p⟩ := h y
  exact ⟨K,_,K.R,f,σ,k.toOpenChart,K.coherent,p⟩

def thick : Thickening S e.functions where
  π := e.π
  comm := fun a b => h.comm a b
  onto := fun s x hx => e.red_onto s x hx
  finite y := by
    obtain ⟨K,f,σ,k,_,x,rfl⟩ := h y
    exact k.reduction.finite x
  nil y := by
    obtain ⟨K,f,σ,k,_,x,rfl⟩ := h y
    exact k.reduction.nil x

variable {K : AnalyticSpace} {f : TopCat.of K ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow K.R S f}

def lift (k : Compatible K.T e σ) : Layers.Lift K.T h.thick k.map :=
  ⟨σ,k.reduction.square⟩

theorem presented : Presented h.thick c := by
  intro y
  obtain ⟨K,f,σ,k,d,x,rfl⟩ := h y
  exact Ringed.OpenChart.presentedAt (u := h.lift k) k.toOpenChart
    (K.presented x) ((preserves_iff _).mpr d)

variable [LocallyCompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

def space : AnalyticSpace where
  carrier := Y
  A := e.functions
  atlas := h.atlas
  R := S
  T := h.thick
  scalars := c
  presented := h.presented
  coherent := h.coherent

def inclusion (k : Compatible K.T e σ) (d : ∀ z : ℂ, pull σ ⊤ (c z) = K.scalars z) :
    K ⟶ h.space := ⟨f,k.map,h.lift k,(preserves_iff _).mpr d⟩

theorem immersion (k : Compatible K.T e σ) (d : ∀ z : ℂ, pull σ ⊤ (c z) = K.scalars z) :
    AnalyticSpace.OpenImmersion (h.inclusion k d) := ⟨k.embedding,k.stalk_bijective⟩
end Covered
end Oka.Grauert.Evaluated
