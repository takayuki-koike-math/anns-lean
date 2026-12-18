module

public import Oka.LinkMapNatural
public import Oka.SupportModel
public import Oka.CechSequence

/-! Naturality of the explicit Čech class on an open set carrying the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Cartan Serre Resolution Canonical
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {I : Type} {Ω : I → Opens X}
variable {U : Opens X} {l : List I} {n q r : ℕ}
variable (a : M ⟶ N) {P : InjectiveResolution M} (Q : InjectiveResolution N)
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D O V : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

variable {σ}

theorem Represents.mapped {x : Sec (sheaf σ M Ω l (q+1)) D} {s : Sec (push σ (syz P q)) D}
    (h : Represents σ P x s) :
    Represents σ Q (action (CoverComplex.arrow σ Ω l a (q+1)) D x)
      (action ((direct σ).map (syzMap a P Q q)) D s) :=
  Link.mapped a Q h

theorem Represents.map_class {x : Sec (sheaf σ M Ω l (q+1)) D}
    {s : Sec (push σ (syz P q)) D} {t : Sec (push σ (syz Q q)) D}
    (hc : Carries N (pre f D) (l.toFinset.sup Ω))
    (h : Represents σ P x s)
    (k : Represents σ Q (action (CoverComplex.arrow σ Ω l a (q+1)) D x) t) :
    action (ShortComplex.homologyMap (scMap a P Q σ q)) D (action (π σ P q) D s) =
      action (π σ Q q) D t := by
  rw [action_comp,π_natural,← action_comp]
  exact (h.mapped a Q).unique_carried hc k

theorem mapped_section
    (h : Carries M (pre f D) (l.toFinset.sup Ω))
    (k : Carries N (pre f D) (l.toFinset.sup Ω))
    (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0)
    (hy : action ((tower σ N Ω l).d (q+1)) D
      (action (CoverComplex.arrow σ Ω l a (q+1)) D x) = 0) :
    action (ShortComplex.homologyMap (scMap a P Q σ q)) D
      (action (π σ P q) D (repOnSupport P h x hx)) =
    action (π σ Q q) D (repOnSupport Q k _ hy) :=
  (rep_on_support P h x hx).map_class a Q k (rep_on_support Q k _ hy)
end Oka.Grauert.Cech
