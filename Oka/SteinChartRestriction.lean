module

public import Oka.SteinExtension
public import Oka.SteinCartan
public import Oka.EmbeddedStein

/-! Open analytic embeddings. Holomorphic convexity is the only additional
condition needed to pass from a Stein open to a smaller Stein open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {U V W : Opens X} {I : Type} {j : X → Y}


def onOpen (A : Functions X) (U : Opens X) : Functions U where
  R := Open.ring U A.R
  ev x := A.ev ⟨x.val.val,(Open.up_mem U x.val).mpr x.property⟩
  res i x a := A.res (Open.up_mono U i) _ a
  ext := by
    intro W s t h
    apply A.ext
    rintro ⟨_,x,hx,rfl⟩
    exact h ⟨x,hx⟩
  cont := by
    intro W s
    exact (A.cont (U := Open.up U W) s).comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
        (fun x => (Open.up_mem U x.val).mpr x.property))

def SteinOpen (A : Functions X) (U : Opens X) := IsStein (onOpen A U)

structure Chart (A : Functions X) (B : Functions Y) (j : X → Y) : Prop where
  emb : Topology.IsOpenEmbedding j
  pull : ∀ {U : Opens X} {V : Opens Y}, MapsTo j U V → ∀ b : Coeff B.R V,
    ∃ a : Coeff A.R U, ∀ x : U, ∀ hx : j x ∈ V, A.ev x a = B.ev ⟨j x,hx⟩ b
  forward : ∀ (U : Opens X) (a : Coeff A.R U),
    ∃ (V : Opens Y) (b : Coeff B.R V), (V : Set Y) = j '' (U : Set X) ∧
      ∀ x : U, ∀ hx : j x ∈ V, A.ev x a = B.ev ⟨j x,hx⟩ b

theorem chart_of_le (A : Functions X) (i : V ≤ U) :
    Chart (onOpen A V) (onOpen A U) (Set.inclusion i) where
  emb := Topology.IsOpenEmbedding.inclusion i (V.isOpen.preimage continuous_subtypeVal)
  pull := by
    intro T W h b
    have k : Open.up V T ≤ Open.up U W := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨Set.inclusion i x,h hx,rfl⟩
    exact ⟨ρ A.R k b,fun x hx => A.res k _ b⟩
  forward := by
    intro T a
    let W := Open.down U (Open.up V T)
    refine ⟨W,ρ A.R (Open.cut U (Open.up V T)) a,?_,fun x hx => ?_⟩
    · ext y
      constructor
      · rintro ⟨x,hx,e⟩
        exact ⟨x,hx,Subtype.ext e⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
    · exact (A.res (Open.cut U (Open.up V T))
        ⟨x.val.val,(Open.up_mem U (Set.inclusion i x.val)).mpr hx⟩ a).symm

namespace Chart
variable (c : Chart A B j)
include c

theorem globals (b : B.Global) : ∃ a : A.Global, ∀ x, A.val a x = B.val b (j x) := by
  obtain ⟨a,h⟩ := c.pull (U := ⊤) (V := ⊤) (fun _ _ => trivial) b
  exact ⟨a,fun x => h ⟨x,trivial⟩ trivial⟩

theorem tuple (s : I → B.Global) : ∃ t : I → A.Global, A.tuple t = B.tuple s ∘ j := by
  choose t h using fun i => c.globals (s i)
  exact ⟨t,funext fun x => funext fun i => h i x⟩

theorem coords [Fintype I] {s : I → B.Global} {t : I → A.Global}
    (e : A.tuple t = B.tuple s ∘ j) {V : Opens Y} (hc : B.Coordinates s V) :
    A.Coordinates t ⟨j ⁻¹' V,V.isOpen.preimage c.emb.continuous⟩ := by
  constructor
  · intro x hx y hy he
    rw [e] at he
    exact c.emb.injective (hc.inj hx hy he)
  · intro x hx P hp
    have hh : ∀ᶠ y in 𝓝 (j x), ∀ z, j z = y → P z := by
      rw [← c.emb.map_nhds_eq,eventually_map]
      filter_upwards [hp] with w hw z hz
      exact c.emb.injective hz ▸ hw
    rw [e]
    filter_upwards [hc.inverse (j x) hx _ hh] with z hz y hy h
    exact hz (j y) hy h y rfl
  · intro W hW p hp
    let D : Opens Y := ⟨j '' W,c.emb.isOpenMap _ W.isOpen⟩
    have k : D ≤ V := by rintro _ ⟨x,hx,rfl⟩; exact hW hx
    rw [e,Set.image_comp]
    exact hc.image D k (j p) ⟨p,hp,rfl⟩
  · intro p hp W hw a
    obtain ⟨D,b,hD,he⟩ := c.forward W a
    have h : MapsTo j W D := by rw [hD]; exact mapsTo_image _ _
    obtain ⟨g,hg,eq⟩ := hc.repr _ hp D (h hw) b
    rw [e]
    refine ⟨g,hg,?_⟩
    filter_upwards [(c.emb.continuous.tendsto p).eventually eq] with x hx hW
    exact (he ⟨x,hW⟩ (h hW)).trans (hx _)

theorem calculus (H : IsStein B) : A.Calculus := by
  intro I fi s W g hg
  apply A.glue (f := fun x => g (A.tuple s x))
  intro p hp
  obtain ⟨J,fJ,b,V,hv,hc⟩ := H.coordinates (j p)
  obtain ⟨t,e⟩ := c.tuple b
  have hr := (c.coords e hc).repr p hv
  choose u hu he using fun i => hr ⊤ trivial (s i)
  let F := fun z i => u i z
  have hF : AnalyticAt ℂ F (A.tuple t p) := AnalyticAt.pi hu
  have ht : ∀ᶠ y in 𝓝 p, F (A.tuple t y) = A.tuple s y :=
    (eventually_all.mpr he).mono (fun y hy => funext (fun i => (hy i trivial).symm))
  have hh := (hg p hp).comp_of_eq hF ht.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 p, x ∈ W := W.isOpen.mem_nhds hp
  obtain ⟨D,hD,ho,hpD⟩ := mem_nhds_iff.mp (hw.and
    (ht.and (((A.tuple_cont t).tendsto p).eventually hh.eventually_analyticAt)))
  let T : Opens X := ⟨D,ho⟩
  let L : Opens Y := ⟨j '' D,c.emb.isOpenMap _ ho⟩
  obtain ⟨d,hd⟩ := H.calculus b L (g ∘ F) (by
    rintro _ ⟨x,hx,rfl⟩
    have h := (hD hx).2.2
    rw [e] at h
    exact h)
  have hl : MapsTo j T L := mapsTo_image _ _
  obtain ⟨a,ha⟩ := c.pull hl d
  refine ⟨T,fun _ hx => (hD hx).1,hpD,a,fun y => ?_⟩
  refine (ha y (hl y.property)).trans ((hd _).trans (congrArg g ?_))
  have h := (hD y.property).2.1
  rw [e] at h
  exact h

theorem stein (H : IsStein B) (h : ∀ K, IsCompact K → IsCompact (A.hull K)) : IsStein A := by
  refine ⟨h,?_,?_,c.calculus H⟩
  · intro x y hxy
    obtain ⟨b,hb⟩ := H.separate (j x) (j y) (c.emb.injective.ne hxy)
    obtain ⟨a,ha⟩ := c.globals b
    exact ⟨a,by rw [ha,ha]; exact hb⟩
  · intro p
    obtain ⟨J,fJ,b,V,hv,hc⟩ := H.coordinates (j p)
    obtain ⟨t,he⟩ := c.tuple b
    exact ⟨J,fJ,t,_,hv,c.coords he hc⟩
end Chart

end Oka.Grauert
