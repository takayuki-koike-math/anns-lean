module

public import Oka.GenerationSections
public import Oka.LeraySupport

/-! Global cohomology detects mono, epi and iso on the corresponding higher direct images under a map to a Stein space, with proper supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N) (e : M ⟶ N) (q : ℕ)

include u a b H hf hM hk hN

theorem direct_iff :
    Epi ((direct u.σ).map e) ↔ Function.Surjective (action e ⊤) :=
  epi_iff ((direct u.σ).map e) D H
    (coherent_via_iso (zeroth u.σ M).symm (grauert_on_support u a b hf hM 0))
    (coherent_via_iso (zeroth u.σ N).symm (grauert_on_support u a b hk hN 0))

omit a b H hf hM hk hN [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem commute :
    (action (((direct u.σ).rightDerived q).map e) ⊤) ∘ Leray.edge u.σ M q =
      (Leray.edge u.σ N q) ∘ Sheaf.H.map (Canonical.mapAb e) q :=
  funext (Leray.natural u.σ q e)

theorem derived_epi :
    Epi (((direct u.σ).rightDerived q).map e) ↔
      Function.Surjective (Sheaf.H.map (Canonical.mapAb e) q) := by
  rw [epi_iff _ D H (grauert_on_support u a b hf hM q) (grauert_on_support u a b hk hN q),
    ← Function.Surjective.of_comp_iff _ (Leray.bijective q u a b H hf hM).2,commute,
    Function.Surjective.of_comp_iff' (Leray.bijective q u a b H hk hN)]

theorem derived_mono :
    Mono (((direct u.σ).rightDerived q).map e) ↔
      Function.Injective (Sheaf.H.map (Canonical.mapAb e) q) := by
  rw [mono_iff _ D H (grauert_on_support u a b hf hM q) (grauert_on_support u a b hk hN q),
    ← Function.Injective.of_comp_iff' _ (Leray.bijective q u a b H hf hM),commute,
    Function.Injective.of_comp_iff (Leray.bijective q u a b H hk hN).1]

theorem derived_iso :
    IsIso (((direct u.σ).rightDerived q).map e) ↔
      Function.Bijective (Sheaf.H.map (Canonical.mapAb e) q) := by
  rw [Function.Bijective,← derived_epi u a b H hf hM hk hN,← derived_mono u a b H hf hM hk hN]
  exact ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => isIso_of_mono_of_epi _⟩
end Oka.Grauert.Generation
