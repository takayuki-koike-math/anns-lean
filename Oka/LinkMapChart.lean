module

public import Oka.LinkMapClass
public import Oka.FiniteCoverImage

/-! The section-level formula for the chart is unchanged by starting the complex with a zero term. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk Cech Cartan Serre Resolution Canonical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (b : Atlas B) (q : ℕ) (t : M ⟶ N)

theorem chart_value (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (r : ∀ {V : Opens Y}, V ≤ O → SteinOpen B V → Leray M Ω (pre f V) l)
    (i : V ≤ O) (x : Sec (Cech.sheaf u.σ M Ω l (q+1)) V)
    (hx : action ((complex u M Ω l).d (q+1)) V x = 0) :
    (chart u M Ω l q b h r).cl i x hx =
      action (Cech.π u.σ (injectiveResolution M) q) V
        (repOnSupport (injectiveResolution M) (h.mono (pre_le f i) le_rfl) x hx) := by
  cases q <;> rfl

theorem chart_mapped (r : GoodCover R B f Ω l)
    (hM : Coherent R M) (hN : Coherent R N)
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (k : Carries N (pre f O) (l.toFinset.sup Ω))
    (i : V ≤ O) (x : Sec (Cech.sheaf u.σ M Ω l (q+1)) V)
    (hx : action ((complex u M Ω l).d (q+1)) V x = 0)
    (hy : action ((complex u N Ω l).d (q+1)) V
      (action (CoverComplex.arrow u.σ Ω l t (q+1)) V x) = 0) :
    action (ShortComplex.homologyMap (scMap t (injectiveResolution M) (injectiveResolution N) u.σ q))
      V ((chart u M Ω l q b h (fun _ hv => r hM hv)).cl i x hx) =
      (chart u N Ω l q b k (fun _ hv => r hN hv)).cl i _ hy := by
  rw [chart_value,chart_value]
  exact mapped_section t (injectiveResolution N) (h.mono (pre_le f i) le_rfl)
    (k.mono (pre_le f i) le_rfl) x hx hy
end Oka.Grauert.Perfect
