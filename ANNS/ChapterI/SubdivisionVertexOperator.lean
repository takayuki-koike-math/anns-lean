module

public import ANNS.ChapterI.SubdivisionVertexCone

/-! # Recursive subdivision of actual tuple chains

At each simplex, cone its subdivided boundary to a chosen center. The
chain-map identity is independent of the later geometric choice of
center. Barycenters will provide the required support and mesh estimates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.VertexTuples

open SimplicialChains SimplicialCochains
universe u
variable (V : Type u) (center : ∀ n : ℕ,(Fin (n+1) → V) → V)

def subdivision (n : ℕ) : Chains V n →ₗ[ℤ] Chains V n :=
  match n with
  | 0 => LinearMap.id
  | n+1 => lift (simplicial V) (n+1) (fun s ↦
      cone V (center (n+1) s) n (subdivision n (boundary V n (generator (simplicial V) s))))

theorem subdivision_zero (x : Chains V 0) : subdivision V center 0 x=x := rfl

theorem subdivision_generator (n : ℕ) (s : Fin (n+2) → V) :
    subdivision V center (n+1) (generator (simplicial V) s)=
      cone V (center (n+1) s) n (subdivision V center n (boundary V n (generator (simplicial V) s))) :=
  lift_generator (simplicial V) (n+1) _ s

theorem boundary_subdivision (n : ℕ) (x : Chains V (n+1)) :
    boundary V n (subdivision V center (n+1) x)=subdivision V center n (boundary V n x) := by
  suffices h : (boundary V n).comp (subdivision V center (n+1))=
      (subdivision V center n).comp (boundary V n) from
    congrArg (fun f : Chains V (n+1) →ₗ[ℤ] Chains V n ↦ f x) h
  clear x
  induction n with
  | zero =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary V 0 (subdivision V center 1 (generator (simplicial V) s))=
      subdivision V center 0 (boundary V 0 (generator (simplicial V) s))
    rw [subdivision_generator,boundary_cone_zero,subdivision_zero,augmentation_boundary,
      map_zero,sub_zero]
  | succ n ih =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary V (n+1) (subdivision V center (n+2) (generator (simplicial V) s))=
      subdivision V center (n+1) (boundary V (n+1) (generator (simplicial V) s))
    rw [subdivision_generator,boundary_cone]
    have hi := congrArg (fun f : Chains V (n+1) →ₗ[ℤ] Chains V n ↦
      f (boundary V (n+1) (generator (simplicial V) s))) ih
    change boundary V n (subdivision V center (n+1)
      (boundary V (n+1) (generator (simplicial V) s)))=
      subdivision V center n (boundary V n (boundary V (n+1) (generator (simplicial V) s))) at hi
    rw [hi,boundary_square,map_zero,map_zero,sub_zero]

def subdivisionMap : integerComplex (simplicial V) ⟶ integerComplex (simplicial V) where
  f n := ModuleCat.ofHom (subdivision V center n)
  comm' i j hij := by
    have hi : j+1=i := hij
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact boundary_subdivision V center j x

theorem subdivisionMap_apply (n : ℕ) (x : Chains V n) :
    ((subdivisionMap V center).f n).hom x=subdivision V center n x := rfl

end ANNS.VertexTuples
