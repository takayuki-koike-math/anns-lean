module

public import Oka.SupportObstructionRank
public import Oka.CohomologyReducedAction
public import Oka.ParameterDimension
public import Oka.FibreAnalytic

/-! Exact ranks over infinite fibres. There is no assumption about global equations for the point of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {U' W' : Opens X}

open Serre
variable (a : Atlas A)
variable (b : Atlas B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y]
open ComplexStalk


abbrev stalkRank (N : SheafOfModules.{0} R) : ℕ :=
  Module.finrank ℂ (G c (Parameter.image u N 1) p)

include a b hc

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem over_reduced (K : SheafOfModules.{0} A.R)
    (h : OverPoint f p ((Layers.forget T).obj K)) :
    stalkRank u c p ((Layers.forget T).obj K) = rankOne a K := by
  let _ := complexModule ((pull u.σ ⊤).comp c) ((Layers.forget T).obj K) 1
  exact (Canonical.ambient u.σ h 1 c).finrank_eq.trans
    (forget_dim T K _ a (Parameter.pull_scalars u a b c hc) 1)

variable (M) (hf : ProperSupport f M) (hM : Coherent R M)
include hf hM

theorem every_rank (hi : (moduleSupport M ∩ Fiber f p).Infinite) (k : ℕ) :
    let Z := moduleSupport M ∩ Fiber f p
    ∃ (E : Set X) (_ : E.Finite) (h : E ⊆ Z),
      E.ncard = rankZero a Z + k ∧
      Coherent R (relativeIdeal T h) ∧ moduleSupport (relativeIdeal T h) ⊆ Z ∧
      stalkRank u c p (relativeIdeal T h) = rankOne a (QuotientSheaf A Z) + k := by
  let Z := moduleSupport M ∩ Fiber f p
  have hZ := analytic_fibre_support g T a b hM p
  have hk : IsCompact Z := hf.compact isCompact_singleton
  obtain ⟨E,hE,h,hk',hd⟩ := every_excess a hk hZ hi k
  have hs := relative_support T h hk.isClosed
  refine ⟨E,hE,h,hk',relative_coherent T a h hZ hE,hs,?_⟩
  exact (over_reduced u a b c p hc (K A h) (fun _ hx => (hs hx).2)).trans hd
end Oka.Grauert.SupportedFibres
