module

public import Oka.LiftKernelTransport
public import Oka.CoverOpenFamily

/-! The first matrix has the kernel-lifting property for every local regular system at a flat fibre. -/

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

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem maximal_transport (D : Thickening S B) (U : Opens Y) (x : U) :
    (maximal (openThick D U) x).comap (StalkRing.fromOpen S U x).symm.toRingHom =
      maximal D x.val := by
  ext z
  change StalkRing.eval _ _ ((StalkRing.fromOpen S U x).symm z) = 0 ↔
    StalkRing.eval D x.val z = 0
  rw [← open_eval U D x,RingEquiv.apply_symm_apply]

include b hf hM
omit [SecondCountableTopology Y] in
theorem first_lifts (P : Equations S p (maximal D p))
    (reg : RegularSystem P) (flat : FlatAlong u M p d)
    (hs : ∀ i, SteinOpen A (Ω i)) (l : List I) :
    let _ := StalkRing.ring D p
    InitialLaw (terms u c Ω l p M) (maximal D p) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring (openThick D P.U) P.x
  let _ := P.U.isOpen.locallyCompactSpace
  have r : GoodCover (Open.ring (pre f P.U) R) (onOpen B P.U) (Locality.part f P.U)
      (pieces (pre f P.U) Ω) l :=
    good_open_cover T g P.U hs
  have e : BaseRegular (openThick D P.U) P.x P.list :=
    (LocalBase.regular_iff D P.U P.x P.list).mp reg
  have z := along_flat (openLift u P.U) (localSource (f := f) M P.U) P.x
    (subScalars (pre f P.U) d) ((LocalBase.along u M P.U d P.x).mpr flat) e
  have t := r.residue (openLift u P.U) (subScalars P.U c) P.x (subScalars (pre f P.U) d)
    (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM) z e (LocalBase.spans P)
  apply (openTranslation u M Ω l c P.U P.x).initial_law (maximal_transport D P.U P.x)
  intro _ _ _ _ _ s
  exact t.initial s
end Oka.Grauert.Perfect
