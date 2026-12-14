module

public import ANNS.ChapterI.SubdivisionVertexOperator
public import Mathlib.Algebra.Homology.Homotopy

/-! # Explicit homotopy from the identity to recursive subdivision

The correction cones the cycle left after subtracting the subdivided
simplex and the correction on its boundary. All chain identities are
proved for the actual integer tuple complex.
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

def correction (n : ℕ) : Chains V n →ₗ[ℤ] Chains V (n+1) :=
  match n with
  | 0 => 0
  | n+1 => lift (simplicial V) (n+1) (fun s ↦
      cone V (center (n+1) s) (n+1)
        (generator (simplicial V) s-subdivision V center (n+1) (generator (simplicial V) s)-
          correction n (boundary V n (generator (simplicial V) s))))

theorem correction_zero (x : Chains V 0) : correction V center 0 x=0 := rfl

theorem correction_generator (n : ℕ) (s : Fin (n+2) → V) :
    correction V center (n+1) (generator (simplicial V) s)=
      cone V (center (n+1) s) (n+1)
        (generator (simplicial V) s-subdivision V center (n+1) (generator (simplicial V) s)-
          correction V center n (boundary V n (generator (simplicial V) s))) :=
  lift_generator (simplicial V) (n+1) _ s

theorem correction_boundary_zero (x : Chains V 0) :
    boundary V 0 (correction V center 0 x)=x-subdivision V center 0 x := by
  rw [correction_zero,map_zero,subdivision_zero,sub_self]

theorem correction_boundary (n : ℕ) (x : Chains V (n+1)) :
    boundary V (n+1) (correction V center (n+1) x)=
      x-subdivision V center (n+1) x-correction V center n (boundary V n x) := by
  suffices h : (boundary V (n+1)).comp (correction V center (n+1))=
      LinearMap.id-subdivision V center (n+1)-(correction V center n).comp (boundary V n) from
    congrArg (fun f : Chains V (n+1) →ₗ[ℤ] Chains V (n+1) ↦ f x) h
  clear x
  induction n with
  | zero =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary V 1 (correction V center 1 (generator (simplicial V) s))=_
    rw [correction_generator,boundary_cone]
    have hz : boundary V 0
        (generator (simplicial V) s-subdivision V center 1 (generator (simplicial V) s)-
          correction V center 0 (boundary V 0 (generator (simplicial V) s)))=0 := by
      rw [map_sub,map_sub,boundary_subdivision,subdivision_zero,sub_self,
        correction_zero,map_zero,sub_zero]
    rw [hz,map_zero,sub_zero]
    rfl
  | succ n ih =>
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary V (n+2) (correction V center (n+2) (generator (simplicial V) s))=_
    rw [correction_generator,boundary_cone]
    have hi := congrArg (fun f : Chains V (n+1) →ₗ[ℤ] Chains V (n+1) ↦
      f (boundary V (n+1) (generator (simplicial V) s))) ih
    change boundary V (n+1) (correction V center (n+1)
      (boundary V (n+1) (generator (simplicial V) s)))=
      boundary V (n+1) (generator (simplicial V) s)-
        subdivision V center (n+1) (boundary V (n+1) (generator (simplicial V) s))-
        correction V center n (boundary V n (boundary V (n+1) (generator (simplicial V) s))) at hi
    rw [boundary_square,map_zero,sub_zero] at hi
    have hz : boundary V (n+1)
        (generator (simplicial V) s-subdivision V center (n+2) (generator (simplicial V) s)-
          correction V center (n+1) (boundary V (n+1) (generator (simplicial V) s)))=0 := by
      rw [map_sub,map_sub,boundary_subdivision,hi,sub_self]
    rw [hz,map_zero,sub_zero]
    rfl

def correctionComponent (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (integerComplex (simplicial V)).X i ⟶ (integerComplex (simplicial V)).X j := by
  have hj : i+1=j := h
  subst j
  exact ModuleCat.ofHom (correction V center i)

theorem nullCorrectionMap_eq : Homotopy.nullHomotopicMap' (correctionComponent V center)=
    𝟙 (integerComplex (simplicial V))-subdivisionMap V center := by
  ext n : 1
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (by rfl) (by intro l; simp)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact correction_boundary_zero V center x
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n+2) (k₀ := n) (by rfl) (by rfl)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change correction V center n (boundary V n x)+
      boundary V (n+1) (correction V center (n+1) x)=x-subdivision V center (n+1) x
    rw [correction_boundary]
    abel

def subdivisionHomotopy : Homotopy (𝟙 (integerComplex (simplicial V))) (subdivisionMap V center) :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (nullCorrectionMap_eq V center).symm).trans
      (Homotopy.nullHomotopy' (correctionComponent V center)))

end ANNS.VertexTuples
