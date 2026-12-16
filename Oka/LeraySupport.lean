module

public import Oka.LeraySectionSupport

/-! Finiteness and vanishing of ordinary cohomology on the total space are detected on the support of the derived direct image. -/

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
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)

include a b H hf hM

theorem vanishing_iff : Subsingleton ((under M).H q) ↔ IsZero (imageSheaf u.σ M q) := by
  rw [← sections_zero D H (grauert_on_support u a b hf hM q)]
  have e := bijective q u a b H hf hM
  exact ⟨fun h => e.2.subsingleton,fun h => e.1.subsingleton⟩

theorem empty_iff :
    Subsingleton ((under M).H q) ↔ moduleSupport (imageSheaf u.σ M q) = ∅ := by
  rw [vanishing_iff q u a b H hf hM,zero_support]

theorem finite_iff (c : ℂ →+* Coeff S ⊤) (hc : (D.map ⊤).comp c = b.scalars) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    FiniteDimensional ℂ ((under M).H q) ↔ (moduleSupport (imageSheaf u.σ M q)).Finite := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (imageSheaf u.σ M q)
  let e := comparison u a b H hf hM c q
  refine Iff.trans ?_ (finite_sections_iff D c b hc H (grauert_on_support u a b hf hM q))
  exact ⟨fun _ => Module.Finite.of_surjective e.toLinearMap e.surjective,
    fun _ => Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective⟩

theorem support_bound (c : ℂ →+* Coeff S ⊤) (hc : (D.map ⊤).comp c = b.scalars) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    FiniteDimensional ℂ ((under M).H q) →
    (moduleSupport (imageSheaf u.σ M q)).ncard ≤ Module.finrank ℂ ((under M).H q) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (imageSheaf u.σ M q)
  let e := comparison u a b H hf hM c q
  dsimp only
  intro h
  have he := (finite_iff q u a b H hf hM c hc).mp h
  rw [e.finrank_eq]
  exact value_bound D c b hc H (grauert_on_support u a b hf hM q) he
    Subset.rfl (Module.Finite.of_surjective e.toLinearMap e.surjective)
end Oka.Grauert.Leray
