module

public import Oka.GenerationExceptionalExtension

/-! Arbitrary interpolation on closed discrete sets in a holomorphically convex space, with the necessary and sufficient compatibility on the fibres of its reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z K : Set X} {x : X} {U P : Opens X} {h : Z → ℂ}

theorem closed_part (hz : IsClosed Z) (d : _root_.IsDiscrete Z) (K : Set X) :
    IsClosed (Z ∩ K) := by
  have := d.to_subtype
  rw [← Subtype.image_preimage_val]
  exact hz.isClosedMap_subtypeVal _ (isClosed_discrete _)

def Compatible (A : Functions X) (h : Z → ℂ) :=
  ∀ x y : Z, Convexity.Same A x y → h x = h y

theorem constant_near (a : Atlas A) (e : Compatible A h)
    (hz : IsClosed Z) (d : _root_.IsDiscrete Z) (p : Convexity.Space A) {K : Set X}
    (i : K ⊆ Fiber (Convexity.π A) p) :
    ExtendsNear A h K := by
  let F := Fiber (Convexity.π A) p
  let U : Opens X := ⟨(Z ∩ Fᶜ)ᶜ,(closed_part hz d Fᶜ).isOpen_compl⟩
  have l : K ⊆ U := fun _ hx k => k.2 (i hx)
  have j : ∀ y : U, y.val ∈ Z → y.val ∈ F :=
    fun y hy => Classical.byContradiction fun k => y.property ⟨hy,k⟩
  by_cases r : (Z ∩ F).Nonempty
  · obtain ⟨x,hx,k⟩ := r
    refine ⟨U,l,ρ A.R le_top (a.scalars (h ⟨x,hx⟩)),fun y hy => ?_⟩
    rw [A.res,a.ev_scalars]
    exact e _ _ ((Convexity.same A x y).mp
      ((show Convexity.point A x = p from k).trans (show Convexity.point A y.val = p from j y hy).symm))
  · exact ⟨U,l,0,fun y hy => (r ⟨y,hy,j y hy⟩).elim⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (d : Convexity.Convex A)
include a d

theorem interpolation (hz : IsClosed Z) (hd : _root_.IsDiscrete Z) :
    (∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔ Compatible A h := by
  constructor
  · rintro ⟨t,ht⟩ x y k
    exact (ht x).symm.trans ((k t).trans (ht y))
  · intro e
    apply (convex_extension a d (a.analytic_discrete hz (Convexity.isolated hd))
      (Convexity.regular a hd h)).mpr
    exact fun p => constant_near a e hz hd p inter_subset_right

theorem all_interpolation (hz : IsClosed Z) (hd : _root_.IsDiscrete Z) :
    (∀ h : Z → ℂ, ∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔
      Set.InjOn (Convexity.point A) Z := by
  refine ⟨?_,fun w h => (interpolation a d hz hd).mpr fun x y e =>
    congrArg h (Subtype.ext (w x.property y.property ((Convexity.same A _ _).mpr e)))⟩
  intro r x hx y hy e
  let l : Z → ℂ := fun z => if z.val = x then 0 else 1
  have he := (interpolation a d hz hd).mp (r l) ⟨x,hx⟩ ⟨y,hy⟩ ((Convexity.same A _ _).mp e)
  by_contra j
  simp [l,Ne.symm j] at he
end Oka.Grauert.Generation
