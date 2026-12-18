module

public import Oka.FormalFrameBasis

/-! A compatible system comes from an actual class on the inverse image of the fibre exactly when all its coordinates descend. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)

theorem descends (w : threads u q p d M l) :
    let _ := StalkRing.ring D p
    w ∈ Set.range (into u q p d M l) ↔
      ∀ i, (equiv u q c p d l a b hf hM x h).symm w i ∈
        Set.range (AdicCompletion.of (P p) (stalk S p)) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let e := equiv u q c p d l a b hf hM x h
  constructor
  · rintro ⟨t,rfl⟩ i
    obtain ⟨y,rfl⟩ := (TraceFrame.basis u q c p hf x h).surjective t
    refine ⟨y i,?_⟩
    have he : e (fun j => AdicCompletion.of (P p) _ (y j)) =
        into u q p d M l (TraceFrame.basis u q c p hf x h y) :=
      constant u q c p d l a b hf hM x h y
    exact congrFun ((e.symm_apply_apply _).symm.trans (congrArg e.symm he)) i
  intro t
  choose y hy using t
  refine ⟨TraceFrame.evaluate u q p x y,?_⟩
  exact (constant u q c p d l a b hf hM x h y).symm.trans
    ((congrArg e (funext hy)).trans (e.apply_symm_apply w))

include a b hf hM hp s in
theorem coordinates (w : threads u q p d M l) :
    ∃! z : I → baseRing D p P, ∀ n,
      TraceFrame.atLevel u q c p d l hf x hp s n (truncate D p P n z) =
        ev u q p d M l n w := by
  let _ := onThreads u q p d l M
  let e := stableEquiv u q c p d l a b hf hM x hp s
  have g := projection u q c p d l a b hf hM x hp s
  refine ⟨e.symm w,fun n => (g _ n).symm.trans
    (congrArg (ev u q p d M l n) (e.apply_symm_apply w)),?_⟩
  intro z hz
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  exact TraceTower.ext u q p d M l fun n => (g z n).trans (hz n)
end Oka.Grauert.FormalFrame
