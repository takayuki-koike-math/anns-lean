module

public import Oka.RestrictionTrivial

/-! On each reduced locally closed layer, all higher direct images are simultaneously locally trivial as sheaves. Their ranks are the minimal numbers of generators on the ambient base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (c : ℂ →+* Coeff S ⊤) {p : Y} {P E K : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b hf hM hc

theorem joint (n : ℕ) (p : stratum u M c n) :
    ∃ U : Opens Y, p.val ∈ U ∧ ∃ m : ℕ,
      (∀ q ≥ m, ZeroOn (Parameter.image u M q) U) ∧
      (∀ q, ImageRank.TrivialOn
        (sheaf D c (Parameter.image u M q) (stratum u M c n))
        (cut (stratum u M c n) U) (ranks u M c q p.val)) ∧
      ∀ y ∈ U, y ∈ stratum u M c n → ∀ Z : components A (moduleSupport M),
        (∃ x ∈ Z.val, f x = y) ↔ ∃ x ∈ Z.val, f x = p.val := by
  obtain ⟨V,i,m,z,r,h⟩ := Components.joint u M c a b hf hM hc p.property
  exact ⟨V,i,m,z,fun q => trivial_on D c _ (r q),h⟩

theorem on_stratum (n : ℕ) (p : stratum u M c n) (q : ℕ) :
    FreeNear (sheaf D c (Parameter.image u M q) (stratum u M c n)) p (ranks u M c q p.val) := by
  obtain ⟨V,i,_,_,r,_⟩ := joint u M c a b hf hM hc n p
  exact ⟨cut (stratum u M c n) V,i,r q⟩

theorem relative (p : E)
    (k : ∀ᶠ y in 𝓝 p.val, y ∈ E → ∀ q, ranks u M c q y = ranks u M c q p.val) :
    ∃ V : Opens E, p ∈ V ∧ ∀ q, ImageRank.TrivialOn
      (sheaf D c (Parameter.image u M q) E) V (ranks u M c q p.val) := by
  obtain ⟨U,h,_,_,t⟩ := Components.common u M c a b hf hM hc k
  exact ⟨cut E U,h,fun q => trivial_on D c _ (t q)⟩
end Oka.Grauert.Restriction
