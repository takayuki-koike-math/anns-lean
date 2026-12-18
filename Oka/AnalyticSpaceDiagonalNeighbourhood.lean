module

public import Oka.AnalyticSpacePointUniqueness
public import Oka.AnalyticSpaceBaseSquare

/-! An open neighbourhood along the diagonal of a fibre product contains both projections over a sufficiently small open part. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

namespace Diagonal
variable {f : X ⟶ Y} {p q : W ⟶ X} (sq : IsPullback p q f f)
include sq

theorem small (a : p.base w = x) (b : q.base w = x) (V : Opens W) (h : w ∈ V) :
    ∃ U : Opens X, x ∈ U ∧ ∀ t : W, p.base t ∈ U → q.base t ∈ U → t ∈ V := by
  have m : (V : Set W) ∈ 𝓝 w := V.isOpen.mem_nhds h
  rw [(BaseChange.embedding sq).nhds_eq_comap] at m
  obtain ⟨K,hk,l⟩ := mem_comap.mp m
  change K ∈ 𝓝 (p.base w,q.base w) at hk
  rw [a,b] at hk
  obtain ⟨S,s,T,t,r⟩ := mem_nhds_prod_iff.mp hk
  obtain ⟨U,k,o,u⟩ := mem_nhds_iff.mp (inter_mem s t)
  exact ⟨⟨U,o⟩,u,fun z i j => l (show (p.base z,q.base z) ∈ K from r ⟨(k i).1,(k j).2⟩)⟩

theorem mono_near (a : p.base w = x) (b : q.base w = x) (e : AgreeNear p q w) :
    ∃ U : Opens X, x ∈ U ∧ Mono (OpenPart.inclusion U ≫ f) := by
  obtain ⟨V,h,l⟩ := e
  obtain ⟨U,u,k⟩ := small sq a b V h
  refine ⟨U,u,⟨?_⟩⟩
  intro T r s t
  let i := OpenPart.inclusion U
  have v : (r ≫ i) ≫ f = (s ≫ i) ≫ f := by rwa [Category.assoc,Category.assoc]
  let g := sq.lift (r ≫ i) (s ≫ i) v
  have a' : g ≫ p = r ≫ i := sq.lift_fst _ _ _
  have b' : g ≫ q = s ≫ i := sq.lift_snd _ _ _
  have m (z : T) : g.base z ∈ V := by
    apply k
    · rw [← comp_apply g p,a']
      exact (r.base z).property
    · rw [← comp_apply g q,b']
      exact (s.base z).property
  apply (cancel_mono i).mp
  rw [← a',← b',← OpenPart.lift_comp V g m,Category.assoc,Category.assoc,l]

end Diagonal
end Oka.Grauert.AnalyticSpace
