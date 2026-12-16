module

public import Oka.OpenDirect
public import Oka.Montel

/-! Stein bases, compactness coordinates and proper holomorphic maps restrict to open subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}


def nested (U : Opens Y) (W : Opens U) : W ≃ₜ up U W where
  toFun x := ⟨x.val.val,(up_mem U x.val).mpr x.property⟩
  invFun x := ⟨⟨x.val,up_le U x.property⟩,(up_mem U _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem nested_chart (B : Functions Y) (U : Opens Y) (W : Opens U) :
    Chart (onOpen (onOpen B U) W) (onOpen B (up U W)) (nested U W) where
  emb := (nested U W).isOpenEmbedding
  pull := by
    intro P Q h s
    have i : up U (up W P) ≤ up (up U W) Q := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨nested U W x,h hx,rfl⟩
    exact ⟨ρ B.R i s,fun x hx => B.res i _ s⟩
  forward := by
    intro P a
    let L : Opens (up U W) := ⟨nested U W '' P,(nested U W).isOpenMap _ P.isOpen⟩
    have i : up (up U W) L ≤ up U (up W P) := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨L,ρ B.R i a,rfl,fun x hx => (B.res i
      ⟨x.val.val.val,(up_mem _ (nested U W x.val)).mpr hx⟩ a).symm⟩

theorem sub_atlas [T2Space Y] (b : Atlas B) (U : Opens Y) : Atlas (onOpen B U) := by
  intro p W hp
  obtain ⟨D,i,hp,h⟩ := b p (up U W) ((up_mem U p).mpr hp)
  let Z := down U D
  have he : SteinOpen B (up U Z) := by rwa [up_down U (i.trans (up_le U))]
  let e := nested U Z
  let c := nested_chart B U Z
  refine ⟨Z,lift U i,hp,c.stein he ?_⟩
  intro K hK
  let H := onOpen (onOpen B U) Z
  let L := onOpen B (up U Z)
  have hL : IsCompact (L.hull (e '' K)) := IsStein.convex he _ (hK.image e.continuous)
  apply (hL.image e.symm.continuous).of_isClosed_subset (H.hull_closed K)
  intro y hy
  exact ⟨e y,hull_maps c.globals hy,e.symm_apply_apply _⟩

theorem sub_smooth (sm : Smooth B) (U : Opens Y) : Smooth (onOpen B U) := by
  intro W
  let e := nested U W
  obtain ⟨c⟩ := sm (up U W)
  refine ⟨⟨fun p => c.n (e p),fun p => c.r (e p),fun p => c.pos _,
    fun p => e.symm ∘ c.φ (e p),fun p => ?_,fun p => ?_,fun p => ?_,?_,?_⟩⟩
  · simp [c.centre]
  · exact e.symm.continuous.comp_continuousOn (c.cont _)
  · rw [← Filter.map_map,← e.symm_apply_apply p]
    exact (e.symm.isOpenEmbedding.map_nhds_eq _).ge.trans (Filter.map_mono (c.openAt _))
  · intro s p
    exact c.forward s (e p)
  · intro g h
    obtain ⟨s,hs⟩ := c.backward (g ∘ e.symm) (fun x => by
      obtain ⟨p,rfl⟩ := e.surjective x
      exact h p)
    exact ⟨s,funext fun y => (congrFun hs (e y)).trans (congrArg g (e.symm_apply_apply _))⟩

def sub_map (g : Map A B f) (U : Opens Y) :
    Map (onOpen A (pre f U)) (onOpen B U) (part f U) where
  ringMap := partHom g.ringMap U
  ev := by
    intro V a x
    exact (A.res (eq_pre U f V).le ⟨x.val.val,(up_mem _ x.val).mpr x.property⟩
      (pull g.ringMap (up U V) a)).trans (g.ev a _)

theorem sub_proper [T2Space Y] [LocallyCompactSpace Y] (h : IsProperMap f) (U : Opens Y) :
    IsProperMap (part f U) := by
  let _ := U.isOpen.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(part f U).hom.continuous,?_⟩
  intro K hk
  apply (pre f U).isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
  have e : Subtype.val '' ((part f U) ⁻¹' K) = f ⁻¹' (Subtype.val '' K) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩
    · rintro ⟨y,hy,e⟩
      let a : pre f U := ⟨x,show f x ∈ U from e ▸ y.property⟩
      exact ⟨a,show part f U a ∈ K from (show y = part f U a from Subtype.ext e) ▸ hy,rfl⟩
  exact (congrArg IsCompact e).mpr (h.isCompact_preimage (hk.image continuous_subtypeVal))

end Oka.Grauert.Locality
