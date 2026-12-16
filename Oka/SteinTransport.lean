module

public import Oka.SteinA

/-! Change the name of the structure sheaf before instantiating dependent module types. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {M : SheafOfModules.{0} A.R} {E : Tower A}


variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {N : SheafOfModules.{0} R}

theorem IsStein.transportB (H : IsStein A) (e : R = A.R)
    (h : Coherent R N) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj N).H q) := by
  subst R
  exact H.theoremB h hq

theorem IsStein.transportA (H : IsStein A) (e : R = A.R) (h : Coherent R N) :
    Epi (N.freeHomEquiv.symm (id : N.sections → N.sections)) := by
  subst R
  exact H.theoremA h

end Oka.Stein
