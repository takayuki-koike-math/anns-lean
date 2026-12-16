module

public import Oka.ConvexReduction
public import Oka.SteinFactorUniqueness

/-! Comparison with any proper surjective map to a holomorphically separable space with the direct-image structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

def Separates (A : Functions X) := ∀ x y : X, x ≠ y → ∃ s : A.Global, A.val s x ≠ A.val s y

open SteinFactor (hom)

variable {f : TopCat.of X ⟶ TopCat.of Y}

theorem same_of_full (h : SteinFactor.FullPull A B f) {x y : X} (e : f x = f y) :
    Same A x y := by
  intro s
  let k : pre f ⊤ ≤ ⊤ := le_top
  obtain ⟨t,ht⟩ := h.lift ⊤ (ρ A.R k s)
  have d (z : X) : A.val s z = B.val t (f z) :=
    (A.res k ⟨z,trivial⟩ s).symm.trans (ht ⟨z,trivial⟩)
  rw [d,d,e]

variable [LocallyCompactSpace X] (H : Convex A) [T2Space X] [SecondCountableTopology X] (a : Atlas A)

theorem uniqueness (u : Map A B f) (k : Separates B) [IsIso u.ringMap]
    (h : IsProperMap f) (hs : Function.Surjective f) :
    ∃! e : Space A ≃ₜ Y, Chart (functions H a) B e ∧ π A ≫ hom e = f := by
  obtain ⟨r,⟨⟨v⟩,t⟩,_⟩ := universal H a u k
  have d (x : X) : r (point A x) = f x :=
    congrArg (fun l : TopCat.of X ⟶ TopCat.of Y => l x) t
  have full := SteinFactor.full_of_iso u hs
  have hi : Function.Injective r := by
    intro z w e
    obtain ⟨x,rfl⟩ := (quotient A).surjective z
    obtain ⟨y,rfl⟩ := (quotient A).surjective w
    exact (same A x y).mpr (same_of_full full ((d x).symm.trans (e.trans (d y))))
  have ho : Function.Surjective r := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨point A x,d x⟩
  let l := Equiv.ofBijective r ⟨hi,ho⟩
  have he : l.symm ∘ f = point A := funext fun x =>
    l.injective ((l.apply_symm_apply (f x)).trans (d x).symm)
  have hc : Continuous l.symm := (h.isClosedMap.isQuotientMap h.continuous hs).continuous_iff.mpr
    (by rw [he]; exact (quotient A).continuous)
  let e : Space A ≃ₜ Y := ⟨l,r.hom.continuous,hc⟩
  have j : f ≫ hom e.symm = π A := by ext1 x; exact congrFun he x
  have w : Map A (functions H a) (f ≫ hom e.symm) := by rw [j]; exact projection H a
  refine ⟨e,⟨SteinFactor.biholomorphic v (full.descend _ w),t⟩,?_⟩
  intro e' h'
  exact Homeomorph.ext fun z => congrArg (fun l : TopCat.of (Space A) ⟶ TopCat.of Y => l z)
    (unique (h'.2.trans t.symm))

include a in
theorem stein_iff : IsStein A ↔ Convex A ∧ Separates A := by
  refine ⟨fun b => ⟨b.convex,b.separate⟩,?_⟩
  rintro ⟨b,h⟩
  have : IsIso (Map.id A).ringMap := inferInstanceAs (IsIso (𝟙 A.R))
  obtain ⟨e,⟨c,_⟩,_⟩ := uniqueness b a (Map.id A) h isProperMap_id Function.surjective_id
  exact SteinFactor.stein_homeo (SteinFactor.chart_inverse c) (stein b a)
end Oka.Grauert.Convexity
