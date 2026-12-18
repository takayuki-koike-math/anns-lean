module

public import Oka.LinkMapChart

/-! Naturality of the chart class of a cocycle in a stalk. -/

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

theorem map_cycle (x : Sec (Cech.sheaf u.σ M Ω l (q+1)) V)
    (hx : action ((complex u M Ω l).d (q+1)) V x = 0) :
    action ((complex u N Ω l).d (q+1)) V
      (action (CoverComplex.arrow u.σ Ω l t (q+1)) V x) = 0 := by
  have g : CoverComplex.arrow u.σ Ω l t (q+1) ≫ (complex u N Ω l).d (q+1) =
      (complex u M Ω l).d (q+1) ≫ CoverComplex.arrow u.σ Ω l t (q+2) := by
    ext W s
    exact δ_act (l := l) (Ω := Ω) (U := pre f W.unop) (n := q+1) t s
  exact (congrArg (fun a => action a V x) g).trans
    ((congrArg (action (CoverComplex.arrow u.σ Ω l t (q+2)) V) hx).trans (map_zero _))

theorem chart_natural (r : GoodCover R B f Ω l)
    (hM : Coherent R M) (hN : Coherent R N)
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (k : Carries N (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) (x : CZ c ((complex u M Ω l).d (q+1)) p)
    (y : CZ c ((complex u N Ω l).d (q+1)) p) (e : push u c Ω l p t (q+1) x.val = y.val) :
    morph c p (ShortComplex.homologyMap
      (scMap t (injectiveResolution M) (injectiveResolution N) u.σ q))
      (classes c (chart u M Ω l q b h (fun _ hv => r hM hv)) hp x) =
      classes c (chart u N Ω l q b k (fun _ hv => r hN hv)) hp y := by
  obtain ⟨V,i,hv,s,hs,he⟩ := rep_ker c _ x hp
  let a := CoverComplex.arrow u.σ Ω l t (q+1)
  have g : ComplexStalk.germ c _ hv (action a V s) = y.val := by
    exact (morph_germ c a hv s).symm.trans ((congrArg (morph c p a) he).trans e)
  change morph c p _ (assign c _ hp x) = assign c _ hp y
  rw [assign_eq c _ hp i hv s hs he,assign_eq c _ hp i hv _ (map_cycle u q t s hs) g,
    morph_germ,chart_mapped u b q t r hM hN]
end Oka.Grauert.Perfect
