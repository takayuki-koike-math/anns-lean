module

public import Oka.LerayNatural
public import Oka.SerreSupport

/-! The Leray isomorphism over Stein targets with proper support, for analytic spaces with nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} (J : InjectiveResolution M) (q : ℕ)

def linear (c : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    let _ := sectionsModule c (imageSheaf σ M q)
    (under M).H q →ₗ[ℂ] Sec (imageSheaf σ M q) ⊤ := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := sectionsModule c (imageSheaf σ M q)
  exact { edge σ M q with map_smul' := fun z x => edge_smul σ q (c z) x }

def equiv (c : ℂ →+* Coeff S ⊤) (h : Good σ J) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    let _ := sectionsModule c (imageSheaf σ M q)
    (under M).H q ≃ₗ[ℂ] Sec (imageSheaf σ M q) ⊤ := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := sectionsModule c (imageSheaf σ M q)
  exact LinearEquiv.ofBijective (linear σ c M q) (edge_bijective σ J q h)

variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
include a b H hf hM

theorem stein : Good u.σ J := by
  constructor
  · intro n
    exact D.theoremB H (coherent_via_iso (zeroth u.σ M).symm
      (grauert_on_support u a b hf hM 0)) (Nat.succ_pos n)
  · intro i n
    exact D.theoremB H (coherent_via_iso (Cech.iso u.σ J i).symm
      (grauert_on_support u a b hf hM i)) (Nat.succ_pos n)

theorem bijective : Function.Bijective (edge u.σ M q) :=
  edge_bijective _ (injectiveResolution M) q (stein _ u a b H hf hM)

def comparison (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
    (c : ℂ →+* Coeff S ⊤) (q : ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    let _ := sectionsModule c (imageSheaf u.σ M q)
    (under M).H q ≃ₗ[ℂ] Sec (imageSheaf u.σ M q) ⊤ :=
  equiv u.σ (injectiveResolution M) q c (stein _ u a b H hf hM)
end Oka.Grauert.Leray
