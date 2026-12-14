module

public import ANNS.ChapterI.IntegralLinearOpenComplexComparison

/-! # Composition of the actual maps of open cochain complexes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace

namespace ANNS.Integral.LinearOpenPresheaf.Hom

universe u v w z
variable {M : Type u} [TopologicalSpace M]
    {K : LinearOpenPresheaf.{u,v} M} {L : LinearOpenPresheaf.{u,w} M} {N : LinearOpenPresheaf.{u,z} M}

def comp (g : Hom L N) (f : Hom K L) : Hom K N where
  component W := (g.component W).comp (f.component W)
  natural U V h x := by
    change g.component U (f.component U (K.restriction U V h x))=
      N.restriction U V h (g.component V (f.component V x))
    rw [f.natural,g.natural]

end ANNS.Integral.LinearOpenPresheaf.Hom

namespace ANNS.Integral.LinearOpenComplex
open ANNS.Integral.LinearOpenPresheaf

universe u v w z
variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M) (L : ℕ → LinearOpenPresheaf.{u,w} M)
    (N : ℕ → LinearOpenPresheaf.{u,z} M)
    (δ : ∀ q,Hom (K q) (K (q+1))) (ε : ∀ q,Hom (L q) (L (q+1)))
    (ζ : ∀ q,Hom (N q) (N (q+1)))
    (f : ∀ q,Hom (K q) (L q)) (g : ∀ q,Hom (L q) (N q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (ε q).component W ((f q).component W x))
    (hg : ∀ q W x,(g (q+1)).component W ((ε q).component W x)=
      (ζ q).component W ((g q).component W x))

include hf hg in
theorem comp_d (q : ℕ) (W : Opens M) (x : (K q).obj W) :
    (Hom.comp (g (q+1)) (f (q+1))).component W ((δ q).component W x)=
      (ζ q).component W ((Hom.comp (g q) (f q)).component W x) := by
  change (g (q+1)).component W ((f (q+1)).component W ((δ q).component W x))=_
  rw [hf,hg]
  rfl

variable (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    (hε : ∀ q W x,(ε (q+1)).component W ((ε q).component W x)=0)
    (hζ : ∀ q W x,(ζ (q+1)).component W ((ζ q).component W x)=0)

theorem localMap_comp (W : Opens M) (q : ℕ) :
    localMap K δ hδ N ζ hζ (fun j ↦ Hom.comp (g j) (f j))
      (comp_d K L N δ ε ζ f g hf hg) W q=
        (localMap L ε hε N ζ hζ g hg W q).comp (localMap K δ hδ L ε hε f hf W q) := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (NonnegativeCohomology.boundaries (fun j ↦ (δ j).component W) (fun j ↦ hδ j W) q).mkQ_surjective x
  rfl

end ANNS.Integral.LinearOpenComplex
