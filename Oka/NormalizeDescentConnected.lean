module

public import Oka.NormalizeDescendsAt
public import Oka.NormalizeRing

/-! Connectedness of a fibre follows from local descent of holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem DescendsAt.constant (d : DescendsAt u p) (t : ∀ y, j y = p → Hol B y r)
    {z : Y} (e : j q = p) (i : j z = p) : r q = r z := by
  obtain ⟨_,_,b⟩ := d r t
  exact (b.self_of_nhds q e).symm.trans (b.self_of_nhds z i)

/-- A separation of the fibre would give a nonconstant locally constant germ. -/
theorem DescendsAt.preconnected [T1Space X] [NormalSpace Y] (d : DescendsAt u p) :
    _root_.IsPreconnected (Fiber j p) := by
  have k : IsClosed (Fiber j p) := isClosed_singleton.preimage (ContinuousMap.continuous j.hom)
  apply isPreconnected_closed_iff.mpr
  rintro S T hs ht cov ⟨a,ha⟩ ⟨b,hb⟩
  by_contra e
  have i : Disjoint (Fiber j p ∩ S) (Fiber j p ∩ T) :=
    Set.disjoint_left.mpr fun y s t => e ⟨y,s.1,s.2,t.2⟩
  obtain ⟨U,V,o,l,m,n,z⟩ := normal_separation (k.inter hs) (k.inter ht) i
  let r : Y → ℂ := fun y => if y ∈ U then 1 else 0
  have eq (y : Y) (hy : y ∈ V) : r y = 0 :=
    ite_eq_right fun h => Set.disjoint_left.mp z h hy
  have t (y : Y) (hy : j y = p) : Hol B y r := by
    rcases cov hy with h|h
    · exact hol_one.congr ((o.eventually_mem (m ⟨hy,h⟩)).mono fun _ w => (ite_eq_left w).symm)
    exact hol_zero.congr ((l.eventually_mem (n ⟨hy,h⟩)).mono fun y w => (eq y w).symm)
  exact one_ne_zero (((show r a = 1 from ite_eq_left (m ha)).symm.trans
    (d.constant t ha.1 hb.1)).trans (eq b (n hb)))

theorem DescendsAt.connected [T1Space X] [NormalSpace Y] (d : DescendsAt u p)
    (e : Function.Surjective j) : _root_.IsConnected (Fiber j p) :=
  ⟨e p,d.preconnected⟩
end Oka.Grauert.Normalize
