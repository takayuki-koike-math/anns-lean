module

public import Oka.CoverOpenChain

/-! Compatibility of the entire stalk calculation with restriction to an open subspace of the base. -/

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
variable (U : Opens Y) {Z Z' : Opens U}
variable (M Ω l) (x : U)

abbrev restrictedTerms :=
  terms (openLift u U) (subScalars U c) (pieces (pre f U) Ω) l x (localSource (f := f) M U)

def atOpen :
    let _ := StalkRing.ring D x.val
    let _ := StalkRing.ring (openThick D U) x
    ∀ n, (terms u c Ω l x.val M).X n ≃+ (restrictedTerms u M Ω l c U x).X n
  | 0 => trivialEquiv (initial_zero u M Ω l c x.val)
      (initial_zero (openLift u U) (localSource (f := f) M U) (pieces (pre f U) Ω)
        l (subScalars U c) x)
  | n+1 => (openTerm u M Ω l c U x (n+1)).toAddEquiv

def openTranslation :
    let _ := StalkRing.ring D x.val
    let _ := StalkRing.ring (openThick D U) x
    Translation (StalkRing.fromOpen S U x).symm (terms u c Ω l x.val M)
      (restrictedTerms u M Ω l c U x) := by
  let _ := StalkRing.ring D x.val
  let _ := StalkRing.ring (openThick D U) x
  refine ⟨atOpen u M Ω l c U x,?_,?_⟩
  · rintro (_ | n) z v
    · exact (initial_zero (openLift u U) (localSource (f := f) M U) (pieces (pre f U) Ω)
        l (subScalars U c) x).elim _ _
    · exact openTerm_act u M Ω l c U x (n+1) z v
  · rintro (_ | n) v
    · rw [Cochains.start,Cochains.start,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    · exact openTerm_comm u M Ω l c U x (n+1) v

theorem open_law (q t : ℕ) :
    let _ := StalkRing.ring D x.val
    let _ := StalkRing.ring (openThick D U) x
    RankLaw (StalkRing.eval (openThick D U) x) (restrictedTerms u M Ω l c U x) q t →
      RankLaw (StalkRing.eval D x.val) (terms u c Ω l x.val M) q t := by
  let _ := StalkRing.ring D x.val
  let _ := StalkRing.ring (openThick D U) x
  have e : (StalkRing.eval (openThick D U) x).comp (StalkRing.fromOpen S U x).symm.toRingHom =
      StalkRing.eval D x.val := by
    ext z
    change StalkRing.eval _ _ ((StalkRing.fromOpen S U x).symm z) = _
    rw [← open_eval U D x,RingEquiv.apply_symm_apply]
  dsimp only
  intro h
  exact (openTranslation u M Ω l c U x).rankLaw e h
end Oka.Grauert.Perfect
