module

public import Oka.FlatGermTranslation
public import Oka.FlatConeModulo
public import Oka.FlatExactRows

/-! Termwise flatness of the relative Čech complex at a fibre. Neither a regular base nor global parameters are required. -/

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
variable [T2Space Y] [LocallyCompactSpace Y]
variable (d : ℂ →+* Coeff R ⊤) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (flat : FlatAlong u M p d) (hs : ∀ i, SteinOpen A (Ω i))
include b hf hM flat hs

theorem flat_terms (l : List I) :
    let _ := StalkRing.ring D p
    TermFlat (terms u c Ω l p M) := by
  let _ := StalkRing.ring D p
  dsimp only
  intro j
  apply Module.Flat.of_forall_isTrivialRelation
  intro n z x hx
  obtain ⟨m,a,e,U,hp,v,w,h,hv,hw⟩ := open_equations D b z
  let y : U := ⟨p,hp⟩
  let _ := StalkRing.ring (openThick D U) y
  let _ := U.isOpen.locallyCompactSpace
  have r : GoodCover (Open.ring (pre f U) R) (onOpen B U) (Locality.part f U)
      (pieces (pre f U) Ω) l := good_open_cover T g U hs
  have t : Equational (stalk (Open.ring U S) y)
      (StalkRing.global (Open.ring U S) y ∘ v)
      (fun k => StalkRing.global (Open.ring U S) y ∘ w k) := by
    apply e.ring (StalkRing.fromOpen S U y).symm
    · intro i
      exact (StalkRing.fromOpen S U y).symm_apply_eq.mpr (hv i).symm
    · intro k i
      exact (StalkRing.fromOpen S U y).symm_apply_eq.mpr (hw k i).symm
  have s := r.equational (openLift u U) y (subScalars U c) (subScalars (pre f U) d)
    (sub_atlas b U) (hf.restrict U) (Open.coherent (pre f U) hM) ((LocalBase.along u M U d y).mpr flat)
    h t j
  exact e.trivial ((openTranslation u M Ω l c U y).equations j hv hw s) hx
end Oka.Grauert.Perfect
