module

public import Oka.RestrictionReflect

/-! The counit is an isomorphism on all subspace opens. In particular direct image along an arbitrary induced reduced subspace is fully faithful. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R}
variable (K)

abbrev back := factor D c (𝟙 (push (map D E) K))

theorem back_bijective (P : Opens E) :
    Function.Bijective (action (back D c K) P) := by
  constructor
  · intro s t e
    apply ext D c
    intro x
    apply descend_id_injective D c K x.val
    rw [← output_germ,← output_germ]
    exact congrArg (ComplexStalk.germ (inducedScalars D c E) K x.property) e
  · obtain ⟨U,rfl⟩ := ambient P
    intro t
    exact ⟨restrict D c E (M := push (map D E) K) (U := U) t,
      output_restrict D c (𝟙 (push (map D E) K)) (U := U) t⟩

theorem back_iso : IsIso (back D c K) := by
  have : Mono (back D c K) := by
    constructor
    intro L a b h
    ext P x
    apply (back_bijective D c K P.unop).1
    exact congrArg (fun u : L ⟶ K => action u P.unop x) h
  have : Epi (back D c K) := by
    constructor
    intro L a b h
    ext P x
    obtain ⟨z,rfl⟩ := (back_bijective D c K P.unop).2 x
    exact congrArg (fun u : sheaf D c (push (map D E) K) E ⟶ L => action u P.unop z) h
  exact isIso_of_mono_of_epi _

theorem counit_eq : (adjunction D c E).counit.app K = back D c K := by
  apply hom_ext D c
  rw [back,fac,← unit_eq]
  exact (adjunction D c E).right_triangle_components K

theorem counit_iso (E : Set Y) : IsIso (adjunction D c E).counit := by
  have : ∀ K, IsIso ((adjunction D c E).counit.app K) := by
    intro L
    rw [counit_eq]
    exact back_iso D c L
  exact NatIso.isIso_of_isIso_app _

def fullyFaithful (E : Set Y) : (direct (map D E)).FullyFaithful :=
  let _ := counit_iso D c E
  (adjunction D c E).fullyFaithfulROfIsIsoCounit
end Oka.Grauert.Restriction
