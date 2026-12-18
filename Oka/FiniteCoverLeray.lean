module

public import Oka.FiniteCoverTower

/-! Proper support supplies a finite family of opens, Leray on small Stein sets for all coherent coefficients. -/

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

def GoodCover (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (B : Functions Y)
    (f : TopCat.of X ⟶ TopCat.of Y) (Ω : I → Opens X) (l : List I) : Prop :=
  ∀ {N : SheafOfModules.{0} R} {V : Opens Y}, Coherent R N → SteinOpen B V →
    Leray N Ω (pre f V) l

theorem cover_leray (C : SteinPair A p) [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space Y] (T : Thickening R A) (g : Map A B f) :
    GoodCover R B f C.small C.s.toList :=
  fun hN hV => Layers.Supported.leray (T := T) C g hN hV

theorem GoodCover.models (r : GoodCover R B f Ω l) (a : Atlas A) (b : Atlas B)
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hf : ProperSupport f M) (hM : Coherent R M)
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) :
    HasModels (complex u M Ω l) O := by
  intro q
  exact ⟨_,coherent_via_iso (Cech.iso u.σ (injectiveResolution M) q).symm
    (grauert_on_support u a b hf hM q),⟨chart u M Ω l q b h (fun _ hv => r hM hv)⟩⟩

theorem GoodCover.carries {L : SheafOfModules.{0} R}
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hs : moduleSupport L ⊆ moduleSupport M) :
    Carries L (pre f O) (l.toFinset.sup Ω) :=
  fun x hx ht => h x hx (hs ht)

theorem cover_chart (C : SteinPair A p) (h : C.Covers f M) :
    Carries M (pre f C.base) (C.s.toList.toFinset.sup C.small) := by
  simpa using (show Carries M (pre f C.base) (C.s.sup C.small) from h)
end Oka.Grauert.Perfect
