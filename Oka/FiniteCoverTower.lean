module

public import Oka.FrameFormula
public import Oka.GrauertProperSupport
public import Oka.RegularAlong
public import Oka.CechSequence
public import Oka.SupportModel

/-! The bounded Čech complex with a zero term before degree zero. This term is essential for exactness on cutting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}

def replace_zero {A B M N H : SheafOfModules.{0} S} {d : M ⟶ N}
    (e : Model (0 : A ⟶ M) d H O) : Model (0 : B ⟶ M) d H O where
  cl := e.cl
  onto := e.onto
  res := e.res
  sum := e.sum
  boundary i x y hx hy h := by
    obtain ⟨t,ht⟩ := h
    exact e.boundary i x y hx hy ⟨0,ht⟩
  exact i x hx := by
    rw [e.exact]
    constructor
    · intro h y hy
      obtain ⟨V,j,hv,s,hs⟩ := h y hy
      exact ⟨V,j,hv,0,hs⟩
    · intro h y hy
      obtain ⟨V,j,hv,s,hs⟩ := h y hy
      exact ⟨V,j,hv,0,hs⟩

def complex (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) : Tower S where
  X := CoverComplex.item u.σ M Ω l
  d := CoverComplex.d u.σ M Ω l
  start := rfl
  sq := CoverComplex.sq u.σ M Ω l

theorem bounded : Bounded (complex u M Ω l) (l.length + 1) := by
  intro i hi V
  cases i with
  | zero => omega
  | succ n =>
    constructor
    intro x y
    funext t
    have h := t.bound
    change n + 1 ≤ l.length at h
    omega

def chart (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) (q : ℕ)
    (b : Atlas B) (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (r : ∀ {V : Opens Y}, V ≤ O → SteinOpen B V → Leray M Ω (pre f V) l) :
    Model ((complex u M Ω l).d q) ((complex u M Ω l).d (q+1))
      (Cech.H u.σ (injectiveResolution M) q) O := by
  have H := Cech.model_on_support u.σ (injectiveResolution M) q (b.tests O) h r
  cases q with
  | zero =>
    rw [(Cech.tower u.σ M Ω l).start] at H
    exact replace_zero H
  | succ n => exact H
end Oka.Grauert.Perfect
