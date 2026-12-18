module

public import Oka.CompletedActionHom

/-! Universal property for continuous formal systems, with no continuity assumption on the input map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompletedAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing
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
variable (M : SheafOfModules.{0} R) {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include c a b hf hM

theorem restriction_bijective (N : SheafOfModules.{0} R) (r : ℕ) :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d l N
    let _ := tower u q p d l M
    let _ := tower u r p d l N
    Function.Bijective fun v : threads u q p d M l →ₗ[baseRing D p P] threads u r p d N l =>
      (v.restrictScalars (stalk S p)).comp (into u q p d M l) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let _ := onThreads u r p d l N
  let _ := tower u q p d l M
  let _ := tower u r p d l N
  exact (TraceContinuity.hom_bijective u q c p d a b hf hM l l
    (TraceContinuity.of_le p D le_rfl) N r).comp (fully_faithful u q c p d l M a b hf hM N r)

theorem universal {r : ℕ} (v : TraceTower.H u.σ p M q →ₗ[stalk S p] threads u r p d N l) :
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d l N
    ∃! w : threads u q p d M l →ₗ[baseRing D p P] threads u r p d N l,
      ∀ x, w (into u q p d M l x) = v x := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let _ := onThreads u r p d l N
  let _ := tower u q p d l M
  let _ := tower u r p d l N
  have h := restriction_bijective u q c p d l M a b hf hM N r
  obtain ⟨w,e⟩ := h.surjective v
  exact ⟨w,fun x => DFunLike.congr_fun e x,fun w' hw' =>
    h.injective ((LinearMap.ext hw').trans e.symm)⟩
end Oka.Grauert.CompletedAction
