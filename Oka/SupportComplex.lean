module

public import Oka.SupportModel
public import Oka.ThickComplex

/-! Comparison isomorphisms over opens carrying all the support, also for the graded quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CoverComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


open Cech Locality Stein.Open ZeroObject

def modelOnSupport (M : SheafOfModules.{0} R) (q : ℕ) (basis : Tests P)
    (cover : Carries M (pre f P) (l.toFinset.sup Ω))
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    Model (d σ M Ω l q) (d σ M Ω l (q+1))
      (Cech.H σ (injectiveResolution M) q) P := by
  have a := Cech.model_on_support σ (injectiveResolution M) q basis cover ha
  cases q with
  | zero => exact changeZero a
  | succ q => exact a

def compareOnSupport (M : SheafOfModules.{0} R) (q : ℕ) (basis : Tests P)
    (cover : Carries M (pre f P) (l.toFinset.sup Ω))
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    restrict P (H σ M Ω l q) ≅ restrict P (((direct σ).rightDerived q).obj M) :=
  (resF P S).mapIso (rowIso σ M Ω l q) ≪≫
    Actual.iso (C := ShortComplex.mk _ _ (sq σ M Ω l q)) (modelOnSupport σ M q basis cover ha) ≪≫
    (resF P S).mapIso (Cech.iso σ (injectiveResolution M) q).symm

end Oka.Grauert.CoverComplex


namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Cech CoverComplex
variable (u : Lift T D g) (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I)


variable [T2Space Y]
open Locality Stein.Open
def onSupport (q : ℕ) (basis : Tests P) (cover : Carries (T.graded M) (pre f P) (l.toFinset.sup Ω))
    (ha : ∀ {W : Opens Y}, W ≤ P → basis.good W → Leray (T.graded M) Ω (pre f W) l) :
    restrict P (CoverComplex.H u.σ (T.quotient M) Ω l q) ≅
      restrict P ((forget D).obj (imageModule g q (T.graded M))) :=
  (resF P S).mapIso (layerIso u M Ω l q) ≪≫
    CoverComplex.compareOnSupport _ _ q basis cover ha ≪≫
    (resF P S).mapIso (derivedBottom D g _ q).symm

end Oka.Grauert.Layers
