module

public import Oka.AnalyticSpaceCotangentOpen
public import Oka.AnalyticSpaceOpenNil
public import Oka.AnalyticSpaceTestEquations

/-! Minimal generators of a maximal ideal are realized by a local unramified map to the corresponding affine space. -/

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

theorem parameter_neighbourhood {r : I → X.LocalRing x}
    (h : Ideal.span (Set.range r) = maximalIdeal (X.LocalRing x)) :
    ∃ (U : Opens X) (l : x ∈ U) (s : I → Coeff (OpenPart.space U).R ⊤),
      Forster.First.CoordinatesAt s ⟨x,l⟩ := by
  choose V _ t a w using fun i =>
    StalkRing.repr (r i) (show x ∈ (⊤ : Opens X) from trivial)
  obtain ⟨U,_,l,b⟩ := Thickening.refine_all (show x ∈ (⊤ : Opens X) from trivial) t
  let p : U := ⟨x,l⟩
  let Y := OpenPart.space U
  let f := OpenPart.inclusion U
  let s := fun i => OpenPart.globalSection U (b i) (a i)
  have e (i : I) : f.stalkMap p (r i) = global Y.R p (s i) := by
    apply (fromOpen X.R U p).injective
    exact (OpenPart.on_stalk U p (r i)).trans
      ((w i).symm.trans (OpenPart.globalSection_germ U (b i) (a i) p).symm)
  have g : maximalIdeal (Y.LocalRing p) = Ideal.span (Set.range fun i => global Y.R p (s i)) := by
    rw [← map_maximal (unramified_of_onto (f := f) (x := p)
      ((OpenPart.immersion U).stalk p).surjective)]
    change Ideal.map (f.stalkMap p) (maximalIdeal (X.LocalRing x)) = _
    rw [← h,Ideal.map_span,← Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext e))
  refine ⟨U,l,s,?_⟩
  have k (i : I) : Y.residue p (global Y.R p (s i)) = 0 :=
    (maximal_iff (X := Y) p _).mp (g.symm ▸ Ideal.subset_span (Set.mem_range_self i))
  unfold Forster.First.CoordinatesAt
  change maximalIdeal (Y.LocalRing p) =
    Ideal.span (Set.range fun i => global Y.R p (s i) - Y.scalarAt p (Y.residue p (global Y.R p (s i))))
  simpa only [k,map_zero,sub_zero] using g

theorem minimal_local_map (x : X) :
    ∃ (U : Opens X) (l : x ∈ U) (f : OpenPart.space U ⟶ Coordinates.space (Fin (embeddingDimension x))),
      UnramifiedAt f ⟨x,l⟩ := by
  obtain ⟨r,h⟩ := minimal_parameters x
  obtain ⟨U,l,s,k⟩ := parameter_neighbourhood h
  exact ⟨U,l,Coordinates.morphism s,Coordinates.unramified s id ⟨x,l⟩ k⟩
end Oka.Grauert.AnalyticSpace
