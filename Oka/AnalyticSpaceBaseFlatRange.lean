module

public import Oka.AnalyticSpaceBaseFlatProducts

/-! The proper image contains a neighbourhood of any value admitting a flat preimage. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange TraceTensor


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}

theorem zero_near (F : ClosedIdeal Y) (p : Y) (h : F.ideal p = ⊥) :
    ∀ᶠ y in 𝓝 p, F.ideal y = ⊥ := by
  obtain ⟨U,hp,I,fI,v,e⟩ := F.finite p
  have a (i : I) : germ Y.R hp (v i) = 0 :=
    (Ideal.mem_bot.mp (h ▸ e.mem hp i))
  choose V t l q using fun i => StalkRing.vanishes (a i)
  filter_upwards [U.isOpen.mem_nhds hp,Filter.eventually_all.mpr
    (fun i => (V i).isOpen.mem_nhds (t i))] with y hy r
  apply bot_unique
  rw [e y hy,Nullstellensatz.generated,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  change germ Y.R hy (v i) = 0
  rw [← StalkRing.restrict Y.R (l i) (r i),q,map_zero]

theorem image_near (h : IsProperMap f.base) (x : X) (l : FlatAt f x) :
    ∀ᶠ y in 𝓝 (f.base x), ProperImage.equations f y = ⊥ := by
  apply zero_near (ProperImage.ideal f h)
  exact bot_unique fun a ha => Ideal.mem_bot.mpr
    (l.injective ((show f.stalkMap x a = 0 from ProperImage.to_kernel f x ha).trans (map_zero _).symm))

theorem range_near (h : IsProperMap f.base) (x : X) (l : FlatAt f x) :
    Set.range f.base ∈ 𝓝 (f.base x) := by
  rw [← ProperImage.locus f h]
  filter_upwards [image_near h x l] with y hy
  apply (IdealFamily.zeros_iff Y.T Y.atlas (ProperImage.equations f) y).mpr
  rw [hy]
  exact bot_le

theorem range_clopen (h : IsProperMap f.base) (l : ∀ x, FlatAt f x) :
    IsClopen (Set.range f.base) := by
  refine ⟨h.isClosedMap.isClosed_range,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  exact range_near h x (l x)

theorem open_iff_flat (h : ClosedImmersion f) : OpenImmersion f ↔ ∀ x, FlatAt f x :=
  ⟨fun a => open_flat a,fun l => ⟨⟨h.closed.isEmbedding,(range_clopen h.proper l).isOpen⟩,
    fun x => (flat_iff_bijective h x).mp (l x)⟩⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
