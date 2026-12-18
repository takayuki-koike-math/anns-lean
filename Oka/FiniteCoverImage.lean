module

public import Oka.FiniteCoverSequence
public import Oka.StalkOpenEquiv

/-! The class map from Čech cycles to a stalk of the actual right derived functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

def GoodCover.classes (r : GoodCover R B f Ω l) (b : Atlas B)
    (hM : Coherent R M) (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) (q : ℕ) :
    let _ := StalkRing.ring D p
    Classes (terms u c Ω l p M) q (StalkModule.constants c p)
      (G c (Parameter.image u M q) p) := by
  let _ := StalkRing.ring D p
  have H := chart u M Ω l q b h (fun _ hv => r hM hv)
  exact (stalk_classes D c (C := complex u M Ω l) H hp).via
    (StalkModule.ofIso c p (Cech.iso u.σ (injectiveResolution M) q).symm)

variable [T2Space Y] [LocallyCompactSpace Y]
variable (d : ℂ →+* Coeff R ⊤) {s : List (Coeff S ⊤)}

theorem GoodCover.rank (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O)
    (a : Along u M p d s) (hs : BaseRegular D p s) (e : Spans D p s)
    (hc : (StalkRing.eval D p).comp (StalkModule.constants c p) = RingHom.id ℂ)
    (q : ℕ) :
    let _ := StalkRing.ring D p
    RankLaw (StalkRing.eval D p) (terms u c Ω l p M) q
      (Module.finrank ℂ (G c (Parameter.image u (Adic.Q u M s) q) p)) := by
  let _ := StalkRing.ring D p
  have w := r.residue u c p d b hf hM a hs e
  have H := r.classes u c b (M := Adic.Q u M s) (Adic.coherent T M hM _)
    (GoodCover.carries h (Adic.support T M (s.map (pull u.σ ⊤)))) hp q
  dsimp only
  intro I J K fJ A B a b v x y
  exact Reduces.rankLaw hc w H v x y
end Oka.Grauert.Perfect
