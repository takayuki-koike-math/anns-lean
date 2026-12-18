module

public import Oka.SmoothCurveStage

/-! Pointwise base change over a regular one-dimensional base using a parameter on an arbitrary neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Equations S p (maximal D p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (hp : P.closedAt D)
variable (r : RegularSystem P) (k : FlatAlong u M p d) (n : P.list.length = 1)

include hf hM r k n

omit [LocallyCompactSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem change_injective :
    Function.Injective (LocalAdic.change u M q c p P a hp 1) := by
  have t : Function.Injective (compareAt u M q c p P) :=
    injective (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x
      (of_flat u M c p P hf hM d r k) n
  have e : Function.Injective (chartComparison u M q c p P 1) := by
    rw [chartComparison,mixed_one]
    exact t
  intro x y h
  rw [change_chart,change_chart] at h
  exact (jetChart u M q c p P 1).injective
    (e ((excision u M q c p P a hp 1).injective h))

include b in
theorem change_iff :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) ↔
      ∃ j, LocalRank.FreeNear (Parameter.image u M (q+1)) p j := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  rw [free_chart u M _ c p P a b hf hM,LocalBase.bijective]
  have s := sub_atlas a (pre f P.U)
  have v := sub_atlas b P.U
  let z := openLift u P.U
  let l := localSource (f := f) M P.U
  have t := RegularSequence.criterion z l q (subScalars P.U c) P.x s v (hf.restrict P.U)
    (Open.coherent _ hM) (of_flat u M c p P hf hM d r k) ((P.vanishes_iff D).mpr le_rfl)
  exact t.trans ((stage z l (q+1) (subScalars P.U c) P.x n).trans
    (free_near _ _ _ v (grauert_on_support z s v (hf.restrict P.U) (Open.coherent _ hM) _)
      (spans P) ((LocalBase.regular_iff D P.U P.x P.list).mp r)))
end Oka.Grauert.SmoothCurve
