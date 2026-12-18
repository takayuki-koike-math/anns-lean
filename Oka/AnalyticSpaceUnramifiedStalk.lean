module

public import Oka.AnalyticSpacePointPost
public import Oka.AnalyticSpaceImmersionCoordinates

/-! An unramified map may be cancelled on pointed stalk homomorphisms with the same target point. -/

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

open IsLocalRing

theorem UnramifiedAt.determined {f : X ⟶ Y} (h : UnramifiedAt f x)
    (u v : X.LocalRing x →+* W.LocalRing w)
    (a : ∀ z, u (X.scalarAt x z) = v (X.scalarAt x z))
    (b : ∀ s, u (f.stalkMap x s) = v (f.stalkMap x s))
    (c : ∀ s, W.residue w (v s) = X.residue x s) : u = v := by
  let K := maximalIdeal (W.LocalRing w)
  let J := maximalIdeal (Y.LocalRing (f.base x))
  obtain ⟨n,s,t⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  have l : Ideal.span (Set.range s) = J := t
  refine Coordinates.determined u v K (maximalIdeal.isMaximal _).ne_top
    (f.stalkMap x ∘ s) ?_ (fun i => b (s i)) ?_
  · intro r
    refine ⟨X.scalarAt x (X.residue x r),a _,?_⟩
    rw [Set.range_comp,← Ideal.map_span,l]
    apply h
    rw [maximal_iff,map_sub,X.residue_scalar,sub_self]
  · intro i
    have t : s i ∈ J := l ▸ Ideal.subset_span (Set.mem_range_self i)
    apply (maximal_iff w _).mpr
    rw [c]
    exact (f.residue x (s i)).trans ((maximal_iff _ _).mp t)

theorem UnramifiedAt.cancel {f : X ⟶ Y} (h : UnramifiedAt f x)
    {p q : W ⟶ X} (a : p.base w = x) (b : q.base w = x)
    (e : p ≫ f = q ≫ f) : p.data w = q.data w := by
  apply PointData.of_at a b
  apply h.determined _ _ (fun z => (at_scalar p w a z).trans (at_scalar q w b z).symm)
    _ (at_residue q w b)
  intro s
  have t : (p ≫ f).base w = f.base x := congrArg _ a
  have l : (q ≫ f).base w = f.base x := congrArg _ b
  exact (at_comp p f w a rfl t s).symm.trans
    ((DFunLike.congr_fun (at_equal e w t l) s).trans (at_comp q f w b rfl l s))
end Oka.Grauert.AnalyticSpace
