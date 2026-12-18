module

public import Oka.SectionRingCompact
public import Oka.SectionRingFactor
public import Oka.AnalyticSpaceImmersionStable
public import Oka.ForsterEmbeddingCriterion

/-! Closed immersions and isomorphisms of Stein spaces are detected by the global section map, irrespective of dimension bounds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

theorem mono_of_surjective (H : IsStein X.A) (f : X ⟶ Y)
    (h : Function.Surjective (map f)) : Mono f := by
  constructor
  intro Z a b e
  apply injective H Z
  ext s
  obtain ⟨u,rfl⟩ := h s
  change map (a ≫ f) u = map (b ≫ f) u
  rw [e]

theorem closed_of_surjective (H : IsStein X.A) (f : X ⟶ Y)
    (h : Function.Surjective (map f)) : ClosedImmersion f := by
  have _ := mono_of_surjective H f h
  exact UnitMap.closed f (proper_of_surjective H f h)

theorem closed_iff (H : IsStein Y.A) (f : X ⟶ Y) :
    ClosedImmersion f ↔ IsStein X.A ∧ Function.Surjective (map f) :=
  ⟨fun k => ⟨Forster.stein_of_closed k H,k.extend H⟩,
    fun ⟨h,t⟩ => closed_of_surjective h f t⟩

theorem isIso_iff (H : IsStein Y.A) (f : X ⟶ Y) :
    IsIso f ↔ IsStein X.A ∧ Function.Bijective (map f) := by
  constructor
  · intro a
    have k := ClosedImmersion.of_iso (asIso f)
    exact ⟨Forster.stein_of_closed k H,(epi_iff H f k.proper).mp inferInstance,k.extend H⟩
  rintro ⟨h,i,t⟩
  have k := closed_of_surjective h f t
  have _ := k.mono
  have v : kernel f = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp i
  obtain ⟨g,l,_⟩ := (factor_iff H k (𝟙 Y)).mpr (v.le.trans bot_le)
  refine ⟨g,(cancel_mono f).mp ?_,l⟩
  rw [Category.assoc,l,Category.comp_id,Category.id_comp]
end Oka.Grauert.AnalyticSpace.SectionRing
