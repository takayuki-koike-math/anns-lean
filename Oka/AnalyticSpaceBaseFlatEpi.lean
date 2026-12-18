module

public import Oka.AnalyticSpaceBaseFlatRange

/-! Surjective flat maps are universally epimorphic. Proper flat maps to a connected space are surjective if the source is nonempty. -/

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

theorem surjective_pullback (sq : IsPullback j g f k) (v : Function.Surjective f.base) :
    Function.Surjective g.base := by
  intro z
  obtain ⟨x,t⟩ := v (k.base z)
  obtain ⟨w,_,q⟩ := pair sq x z t
  exact ⟨w,q⟩

theorem epi_of_injective (v : Function.Surjective f.base) (s : ∀ x, Function.Injective (f.stalkMap x)) :
    Epi f := by
  constructor
  intro T a b h
  have e (y : Y) : a.base y = b.base y := by
    obtain ⟨x,rfl⟩ := v y
    exact base_apply h x
  apply Hom.ext e
  intro y P p q t
  obtain ⟨x,rfl⟩ := v y
  exact s x ((comp_stalk f a x _).symm.trans
    ((Hom.agree h x P p q t).trans (comp_stalk f b x _)))

theorem flat_epi (l : ∀ x, FlatAt f x) (v : Function.Surjective f.base) : Epi f :=
  epi_of_injective v fun x => (l x).injective

theorem universally_epi (sq : IsPullback j g f k)
    (l : ∀ x, FlatAt f x) (v : Function.Surjective f.base) : Epi g :=
  flat_epi (fun w => stable sq w (l _)) (surjective_pullback sq v)

theorem proper_surjective [PreconnectedSpace Y] [Nonempty X]
    (h : IsProperMap f.base) (l : ∀ x, FlatAt f x) : Function.Surjective f.base :=
  Set.range_eq_univ.mp ((range_clopen h l).eq_univ (Set.range_nonempty _))

theorem proper_epi [PreconnectedSpace Y] [Nonempty X]
    (h : IsProperMap f.base) (l : ∀ x, FlatAt f x) : Epi f :=
  flat_epi l (proper_surjective h l)

theorem closed_iso [PreconnectedSpace Y] [Nonempty X]
    (h : ClosedImmersion f) (l : ∀ x, FlatAt f x) : IsIso f :=
  ((open_iff_flat h).mpr l).surjective_iso (proper_surjective h.proper l)
end BaseChange
end Oka.Grauert.AnalyticSpace
