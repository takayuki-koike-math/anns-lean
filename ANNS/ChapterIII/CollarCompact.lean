module

public import ANNS.ChapterIII.BumpConnected

/-! # ANNS III.2.158. Uniform local inversion near a compact section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}

/-- Formulated using germs since coordinate expressions are arbitrary
    outside of their source. -/
def LocallyInvertible (f : X → Y) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f =ᶠ[𝓝 x] e

variable {f : X → Y}

theorem LocallyInvertible.near (h : LocallyInvertible f p) :
    ∀ᶠ y in 𝓝 p, LocallyInvertible f y := by
  obtain ⟨e,i,l⟩ := h
  filter_upwards [e.open_source.mem_nhds i,l.eventuallyEq_nhds] with y hy b
  exact ⟨e,hy,b⟩

theorem LocallyInvertible.map (h : LocallyInvertible f p) :
    Filter.map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨e,i,l⟩ := h
  rw [Filter.map_congr l,l.eq_of_nhds,e.map_nhds_eq i]

theorem LocallyInvertible.cont (h : LocallyInvertible f p) : ContinuousAt f p :=
  h.map.le

theorem injective_near [T2Space Y] (k : IsCompact K) (i : InjOn f K)
    (h : ∀ x ∈ K, LocallyInvertible f x) :
    ∃ S : Set X, IsOpen S ∧ K ⊆ S ∧ InjOn f S := by
  let D := {z : X × X | f z.1 = f z.2 → z.1 = z.2}
  have a : K ×ˢ K ⊆ interior D := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases e : f x = f y
    · obtain rfl : x = y := i hx hy e
      obtain ⟨b,m,l⟩ := h x hx
      have u := (b.open_source.eventually_mem m).and l
      filter_upwards [continuousAt_fst.eventually u,continuousAt_snd.eventually u] with z u₁ u₂
      exact fun e => b.injOn u₁.1 u₂.1 (u₁.2.symm.trans (e.trans u₂.2))
    have j : Tendsto (fun z : X × X => (f z.1,f z.2)) (𝓝 (x,y)) (𝓝 (f x,f y)) :=
      ((h x hx).cont.tendsto.comp (continuousAt_fst (p := (x,y))).tendsto).prodMk_nhds
        ((h y hy).cont.tendsto.comp (continuousAt_snd (p := (x,y))).tendsto)
    filter_upwards [j.eventually (isClosed_diagonal.isOpen_compl.eventually_mem
      (show (f x,f y) ∈ (diagonal Y)ᶜ from e))] with z hz
    exact fun e => (hz e).elim
  obtain ⟨H,L,o,u,b,c,g⟩ := generalized_tube_lemma k k isOpen_interior a
  exact ⟨H ∩ L,o.inter u,subset_inter b c,
    fun x hx y hy => show (x,y) ∈ D from interior_subset (g (mk_mem_prod hx.1 hy.2))⟩

theorem inverse_near [T2Space Y] [Nonempty X] (k : IsCompact K) (i : InjOn f K)
    (h : ∀ x ∈ K, LocallyInvertible f x) :
    ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ (e : X → Y) = f := by
  obtain ⟨S,o,u,g⟩ := injective_near k i h
  let T := S ∩ interior {x | LocallyInvertible f x}
  have l : IsOpen T := o.inter isOpen_interior
  have m : K ⊆ T := fun x hx => ⟨u hx,mem_interior_iff_mem_nhds.mpr (h x hx).near⟩
  have j : InjOn f T := g.mono inter_subset_left
  have b (x) (hx : x ∈ T) : LocallyInvertible f x := interior_subset hx.2
  have r : ContinuousOn f T := fun x hx => (b _ hx).cont.continuousWithinAt
  have t : IsOpenMap (T.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (f x.val) ≤ Filter.map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map,l.isOpenEmbedding_subtypeVal.map_nhds_eq,(b _ x.property).map]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (j.toPartialEquiv f T) r t l,m,rfl⟩

end ANNS.ChapterIII.Bumping.Collar


