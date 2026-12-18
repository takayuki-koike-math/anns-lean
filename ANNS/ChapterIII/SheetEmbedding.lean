module

public import ANNS.ChapterIII.RegularProjection
public import ANNS.ChapterIII.EmbeddedImage

/-! # ANNS III.2.43. The regular covering is an embedded complex manifold with the induced analytic structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open ComplexGeometry ComplexGeometry.Atlas ComplexGeometry.Atlas.Ramification

namespace RegularProjection

variable {U : Set (Space m)} {A : Set (Space n)} {f : Space n → Space m}
    (h : RegularProjection f A U)

theorem inclusion : h.atlas.Regular (plain n) Subtype.val := by
  intro z
  obtain ⟨_,s,hs,_,_,hv⟩ := h.sheets z z.property
  have hs' : (plain m).RegularAt (plain n) s (projectOver f A U z) :=
    regular_plain.mpr (plain_iff.mpr hs)
  apply (hs'.comp (h.regular z)).congr
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hv] with w hw
  exact hw w.property.1

theorem embedding : h.atlas.Embedding (plain n) Subtype.val := by
  refine ⟨fun z ↦ (left_inverse_iff (h.inclusion z)).mpr ?_,.subtypeVal⟩
  obtain ⟨_,g,hg,hl,_⟩ := h.localIso z
  have hf : (plain n).RegularAt (plain m) f z.val :=
    regular_plain.mpr (plain_iff.mpr (h.sheets z z.property).1)
  exact ⟨g ∘ f,hg.comp (F := f) (x := z.val) hf,hl⟩

theorem induced {X : Type} [TopologicalSpace X] {C : Atlas X}
    {u : X → overSet f A U} {x : X} :
    C.RegularAt h.atlas u x ↔ C.RegularAt (plain n) (Subtype.val ∘ u) x :=
  h.embedding.cancel.symm

theorem pure_dimension : PureDim h.atlas.object m := (Atlas.pure_iff _).mpr h.pure

theorem unique {D : Atlas (overSet f A U)} (he : D.Embedding (plain n) Subtype.val) :
    D.Equivalent h.atlas :=
  ⟨fun z ↦ h.induced.mpr (he.immersion.regular z),
    fun z ↦ he.cancel.mp (h.inclusion z)⟩

end RegularProjection

theorem ProjectionData.regular_projection {U : Set (Space m)} {A : Set (Space n)}
    {f : Space n → Space m} {d : Space m → ℂ} (P : ProjectionData f A U d) :
    RegularProjection f A (away U d) :=
  ⟨away_open P.base P.analytic,P.cover,fun z hz ↦ P.sheet _ hz.2 z ⟨hz.1,rfl⟩⟩

end ANNS.ChapterIII.Parametrization
