module

public import Oka.AnalyticSpaceNormalizationTests
public import Oka.AnalyticSpaceImageSourceFlat

/-! The flat locus of normalization, and arbitrary base changes testing normality at a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Normalize


namespace Normalization
variable {X : Type} [TopologicalSpace X] {A : Functions X} {p : X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)

theorem flat_iff (w : space a) :
    BaseChange.FlatAt (map a) w ↔ NormalAt A ((map a).base w) := by
  refine ⟨fun h => (normal_iff_exact a _).mpr (ProperImage.exact_of_flat h (proper a)),?_⟩
  intro n
  let t : Points A ((map a).base w) := ⟨w,rfl⟩
  have b := branch_bijective a n t
  rw [← at_branch a t] at b
  exact RingHom.Flat.of_bijective b

theorem universal_at (p : X) :
    NormalAt A p ↔ ∀ (D : AnalyticSpace) (i : D ⟶ ofReduced a) (d : D), i.base d = p →
      ProperImage.equations (pullback.snd (map a) i) d = ⊥ := by
  constructor
  · intro n D i d e
    obtain ⟨w,l⟩ := onto a p
    have b := (flat_iff a w).mpr (show NormalAt A ((map a).base w) from l.symm ▸ n)
    rw [ProperImage.at_of_source_flat (FibreProduct.canonical (map a) i) w b d
      (l.trans e.symm),image_zero,Ideal.map_bot]
  intro b
  apply (normal_iff_tests a p).mpr
  intro D t i _ d e
  rw [ProperImage.comparison_iso_iff,ProperImage.square_iff]
  apply ClosedIdeal.ext
  intro z
  change ProperImage.equations (pullback.snd (map a) i) z =
    Ideal.map (i.stalkMap z) (ProperImage.equations (map a) (i.base z))
  rw [b D i z ((congrArg i.base (t.elim z d)).trans e),image_zero,Ideal.map_bot]

theorem universal :
    Normal A ↔ ∀ (D : AnalyticSpace) (i : D ⟶ ofReduced a),
      IsIso (ProperImage.comparison (FibreProduct.canonical (map a) i) (proper a)) := by
  constructor
  · intro n D i
    apply ProperImage.source_flat
    rintro _ ⟨w,rfl⟩
    exact ⟨w,rfl,(flat_iff a w).mpr (n _)⟩
  exact fun d => (normal_iff_closed a).mpr fun D i _ => d D i
end Normalization
end Oka.Grauert.AnalyticSpace
