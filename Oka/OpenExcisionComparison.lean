module

public import Oka.OpenExcisionCycles

/-! The restriction comparison is a quasi-isomorphism over any target open whose inverse image meets the support only in the chosen source open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OpenExcision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (U : Opens X)
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

variable (J : InjectiveResolution M) {P : Opens Y}

def tests (P : Opens Y) : Tests P where
  good _ := True
  small _ _ hx := ⟨_,le_rfl,hx,trivial⟩

theorem comparison (h : Carries M (pre f P) U) :
    Comparison (cutComplex U σ J) (tests P) := by
  intro n W i _
  cases n with
  | zero =>
    constructor
    · intro x _
      exact ⟨x,0,map_zero _,by rw [map_zero,add_zero]; rfl⟩
    · intro x _ _ _
      exact ⟨x,rfl⟩
  | succ q =>
    have a : Carries M (pre f W) (up U (down U (pre f W))) :=
      fun x hx hs => ⟨⟨x,h x (pre_le f i hx) hs⟩,hx,rfl⟩
    constructor
    · intro x hx
      obtain ⟨y,hy,e⟩ := extend_cycle J q a (Open.cut _ _) x hx
      refine ⟨0,y,hy,?_⟩
      rw [map_zero,zero_add]
      exact e.symm
    · intro x hx y hy
      exact detect_cycle J q a (Open.cut _ _) x hx y hy

def nearby (h : Carries M (pre f P) U) (q : ℕ) :
    Open.restrict P (((direct σ).rightDerived q).obj M) ≅
      Open.restrict P (((direct (along U σ)).rightDerived q).obj (Open.restrict U M)) :=
  (resF P S).mapIso (Cech.iso σ J q) ≪≫
  Actual.iso (C := Cech.sc σ J q)
    (Model.compare (classModel (Cech.K (along U σ) (Locality.resolution U J)) q P)
      (comparison U σ J h)) ≪≫
  (resF P S).mapIso (Cech.iso (along U σ) (Locality.resolution U J) q).symm

def excision (h : moduleSupport M ⊆ U) (q : ℕ) :
    ((direct σ).rightDerived q).obj M ≅
      ((direct (along U σ)).rightDerived q).obj (Open.restrict U M) :=
  overTop (nearby U σ (injectiveResolution M) (fun _ _ a => h a) q)
end Oka.Grauert.OpenExcision
