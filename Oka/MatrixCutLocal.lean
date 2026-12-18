module

public import Oka.MatrixCutCriterion
public import Oka.MatrixCutTransport
public import Oka.LiftKernelFirst

/-! One degree of base change on the closed analytic fibre, detected on the ambient finite matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable {J K L : Type}

include a b hf hM

theorem fibre_test [Finite J] [Finite K] (P : Equations S p (maximal D p))
    (only : P.closedAt D) (reg : RegularSystem P) (flat : FlatAlong u M p d)
    (hs : ∀ i, SteinOpen A (Ω i))
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ) :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) (q+1) ⊥ F G →
      (Function.Bijective (LocalAdic.change u M q c p P a only 1) ↔ KernelLift (maximal D p) F) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring (openThick D P.U) P.x
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  have r : GoodCover (Open.ring (pre f P.U) R) (onOpen B P.U) (Locality.part f P.U)
      (pieces (pre f P.U) Ω) l :=
    good_open_cover T g P.U hs
  have e : BaseRegular (openThick D P.U) P.x P.list :=
    (LocalBase.regular_iff D P.U P.x P.list).mp reg
  have z := along_flat (openLift u P.U) (localSource (f := f) M P.U) P.x
    (subScalars (pre f P.U) d) ((LocalBase.along u M P.U d P.x).mpr flat) e
  dsimp only
  intro F G s
  have w := (openTranslation u M Ω l c P.U P.x).test s
  have j := r.test (openLift u P.U) (subScalars P.U c) P.x (subScalars (pre f P.U) d)
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)
    (restrict_carries P.U h) (show P.x ∈ down P.U O from hp) q z e (LocalBase.spans P) w
  exact (LocalBase.bijective u M q c p P a only).trans
    (j.trans (kernelLift_congr (maximal_transport D P.U P.x)))
end Oka.Grauert.Perfect
