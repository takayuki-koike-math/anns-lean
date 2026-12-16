module

public import Oka.LocalSpan

/-! Recover finite local spans from mathlib's categorical generating sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.SiteSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {Y : Type} [TopologicalSpace Y]
local notation "J" => Opens.grothendieckTopology Y
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)} {U : Opens Y}

theorem local_of_over_cover {V : Over U} {S : Sieve V} (h : S ∈ (J).over U V)
    (p : Y) (hp : p ∈ V.left) : ∃ (W : Over U) (f : W ⟶ V), S f ∧ p ∈ W.left := by
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨W,f,⟨T,g,j,hg,_⟩,hp⟩ := h p hp
  exact ⟨T,g,hg,j.le hp⟩

theorem local_of_twice_cover {V : Over U} {W : Over V} {S : Sieve W}
    (h : S ∈ ((J).over U).over V W) (p : Y) (hp : p ∈ W.left.left) :
    ∃ (T : Over V) (f : T ⟶ W), S f ∧ p ∈ T.left.left := by
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨_,_,⟨T,g,j,hg,_⟩,hp⟩ := local_of_over_cover h p hp
  exact ⟨T,g,hg,j.left.le hp⟩

theorem getSections (M : SheafOfModules R) (hM : M.IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (I : Type) (_ : Fintype I) (s : I → M.val.obj (op V)),
    ∀ (W : Opens Y) (_ : W ≤ V) (t : M.val.obj (op W)) (q : Y), q ∈ W →
      ∃ (T : Opens Y) (j : T ≤ W) (i : T ≤ V), q ∈ T ∧
        ∃ a : I → R.obj.obj (op T), (∑ l, a l • res M (homOfLE i) (s l)) = res M (homOfLE j) t := by
  obtain ⟨σ,hσ⟩ := hM.exists_localGeneratorsData
  obtain ⟨W,f,hw,hp⟩ := σ.coversTop (⊤ : Opens Y) p trivial
  obtain ⟨i,⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hw
  let V := σ.X i
  let G := σ.generators i
  have hG : G.IsFiniteType := hσ.isFiniteType i
  let : Finite G.I := hG.finite
  let : Fintype G.I := Fintype.ofFinite _
  let s : G.I → M.val.obj (op V) := fun k => (G.s k).val (op (sliceTop V))
  refine ⟨V,g.le hp,G.I,inferInstance,s,?_⟩
  intro U hu t q hq
  let W : Over V := Over.mk (homOfLE hu)
  obtain ⟨T,j,hj,hqT⟩ := local_of_over_cover (span_cover (M.over V) G W t) q hq
  refine ⟨T.left,j.left.le,T.hom.le,hqT,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  have hs (k : G.I) : res M (homOfLE T.hom.le) (s k) =
      (show M.val.obj (op T.left) from (G.s k).val (op T)) :=
    (G.s k).property (Over.homMk T.hom : T ⟶ sliceTop V).op
  simp only [hs]
  exact hj

theorem getOverSections (M : SheafOfModules (R.over U)) (hM : M.IsFiniteType) (p : Y) (h : p ∈ U) :
    ∃ (V : Over U) (_ : p ∈ V.left) (I : Type) (_ : Fintype I) (s : I → M.val.obj (op V)),
    ∀ (W : Over V) (t : M.val.obj (op W.left)) (q : Y), q ∈ W.left.left →
      ∃ (T : Over V) (j : T ⟶ W), q ∈ T.left.left ∧
        ∃ a : I → R.obj.obj (op T.left.left),
        (∑ l, a l • res M T.hom (s l)) = res M j.left t := by
  obtain ⟨σ,hσ⟩ := hM.exists_localGeneratorsData
  obtain ⟨W,_,hw,hp⟩ := local_of_over_cover (σ.coversTop (sliceTop U)) p h
  obtain ⟨i,⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hw
  let V := σ.X i
  let G := σ.generators i
  have hG : G.IsFiniteType := hσ.isFiniteType i
  let : Finite G.I := hG.finite
  let : Fintype G.I := Fintype.ofFinite _
  let L : Over V := Over.mk (𝟙 V)
  let s : G.I → M.val.obj (op V) := fun k => (G.s k).val (op L)
  refine ⟨V,g.left.le hp,G.I,inferInstance,s,?_⟩
  intro A t q hq
  obtain ⟨T,j,hj,hqT⟩ := local_of_twice_cover (span_cover (M.over V) G A t) q hq
  refine ⟨T,j,hqT,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  have hs (k : G.I) : res M T.hom (s k) =
      (show M.val.obj (op T.left) from (G.s k).val (op T)) :=
    (G.s k).property (Over.homMk T.hom : T ⟶ L).op
  simp only [hs]
  exact hj

end Oka.SiteSections
