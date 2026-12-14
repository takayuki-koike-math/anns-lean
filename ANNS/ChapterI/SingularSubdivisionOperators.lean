module

public import ANNS.ChapterI.SubdivisionUniversalSimplex

/-! # Actual subdivision and correction on ordinary singular chains

Universal affine chains in the standard simplex are evaluated through
each continuous singular simplex. Both operators are then extended
linearly to mathlib's actual integer singular chain complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.SingularSubdivision

open SimplicialChains SimplicialCochains SmallSingular SubdivisionUniversal
universe u
variable (X : Type u) [TopologicalSpace X]

abbrev Chains (n : ℕ) := Chain (singular X) n

def subdivision (n : ℕ) : Chains X n →ₗ[ℤ] Chains X n :=
  lift (singular X) n (fun s ↦ pushforward (evaluation X s) n
    (VertexTuples.subdivision (Vertex.{u} n) (center n) n (universal n)))

def correction (n : ℕ) : Chains X n →ₗ[ℤ] Chains X (n+1) :=
  lift (singular X) n (fun s ↦ pushforward (evaluation X s) (n+1)
    (VertexTuples.correction (Vertex.{u} n) (center n) n (universal n)))

theorem subdivision_generator (n : ℕ) (s : (singular X) _⦋n⦌) :
    subdivision X n (generator (singular X) s)=pushforward (evaluation X s) n
      (VertexTuples.subdivision (Vertex.{u} n) (center n) n (universal n)) :=
  lift_generator (singular X) n _ s

theorem correction_generator (n : ℕ) (s : (singular X) _⦋n⦌) :
    correction X n (generator (singular X) s)=pushforward (evaluation X s) (n+1)
      (VertexTuples.correction (Vertex.{u} n) (center n) n (universal n)) :=
  lift_generator (singular X) n _ s

theorem subdivision_zero (x : Chains X 0) : subdivision X 0 x=x := by
  have h : subdivision X 0=LinearMap.id := by
    apply SimplicialChains.linearMap_ext
    intro s
    rw [subdivision_generator,VertexTuples.subdivision_zero,evaluation_universal]
    rfl
  exact congrArg (fun f : Chains X 0 →ₗ[ℤ] Chains X 0 ↦ f x) h

theorem correction_zero (x : Chains X 0) : correction X 0 x=0 := by
  have h : correction X 0=0 := by
    apply SimplicialChains.linearMap_ext
    intro s
    rw [correction_generator,VertexTuples.correction_zero,map_zero]
    rfl
  exact congrArg (fun f : Chains X 0 →ₗ[ℤ] Chains X 1 ↦ f x) h

theorem subdivision_face (n : ℕ) (s : (singular X) _⦋n+1⦌) (i : Fin (n+2)) :
    pushforward (evaluation X s) n
      (VertexTuples.subdivision (Vertex.{u} (n+1)) (center (n+1)) n
        (generator (VertexTuples.simplicial (Vertex.{u} (n+1))) (vertices (n+1) ∘ i.succAbove)))=
      subdivision X n (generator (singular X) ((singular X).δ i s)) := by
  rw [universal_face,← VertexTuples.pushforward_subdivision (face n i) (center n) (center (n+1))
    (face_center n i),← pushforward_comp,← evaluation_face,subdivision_generator]

theorem correction_face (n : ℕ) (s : (singular X) _⦋n+1⦌) (i : Fin (n+2)) :
    pushforward (evaluation X s) (n+1)
      (VertexTuples.correction (Vertex.{u} (n+1)) (center (n+1)) n
        (generator (VertexTuples.simplicial (Vertex.{u} (n+1))) (vertices (n+1) ∘ i.succAbove)))=
      correction X n (generator (singular X) ((singular X).δ i s)) := by
  rw [universal_face,← VertexTuples.pushforward_correction (face n i) (center n) (center (n+1))
    (face_center n i),← pushforward_comp,← evaluation_face,correction_generator]

theorem universal_boundary (n : ℕ) :
    VertexTuples.boundary (Vertex.{u} (n+1)) n (universal (n+1))=
      ∑ i : Fin (n+2),(-1 : ℤ)^i.val •
        generator (VertexTuples.simplicial (Vertex.{u} (n+1))) (vertices (n+1) ∘ i.succAbove) :=
  boundary_generator (VertexTuples.simplicial (Vertex.{u} (n+1))) n (vertices (n+1))

theorem subdivision_boundary (n : ℕ) (x : Chains X (n+1)) :
    ((integerComplex (singular X)).d (n+1) n).hom (subdivision X (n+1) x)=
      subdivision X n (((integerComplex (singular X)).d (n+1) n).hom x) := by
  have h : ((integerComplex (singular X)).d (n+1) n).hom.comp (subdivision X (n+1))=
      (subdivision X n).comp ((integerComplex (singular X)).d (n+1) n).hom := by
    apply SimplicialChains.linearMap_ext
    intro s
    change ((integerComplex (singular X)).d (n+1) n).hom
      (subdivision X (n+1) (generator (singular X) s))=_
    rw [subdivision_generator,← pushforward_boundary]
    change pushforward (evaluation X s) n
      (VertexTuples.boundary (Vertex.{u} (n+1)) n
        (VertexTuples.subdivision (Vertex.{u} (n+1)) (center (n+1)) (n+1) (universal (n+1))))=_
    rw [VertexTuples.boundary_subdivision,universal_boundary,map_sum,map_sum]
    change _=subdivision X n (((integerComplex (singular X)).d (n+1) n).hom (generator (singular X) s))
    rw [boundary_generator,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,map_zsmul,subdivision_face]
  exact congrArg (fun f : Chains X (n+1) →ₗ[ℤ] Chains X n ↦ f x) h

def subdivisionMap : integerComplex (singular X) ⟶ integerComplex (singular X) where
  f n := ModuleCat.ofHom (subdivision X n)
  comm' i j hij := by
    have hi : j+1=i := hij
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact subdivision_boundary X j x

theorem correction_boundary_zero (x : Chains X 0) :
    ((integerComplex (singular X)).d 1 0).hom (correction X 0 x)=x-subdivision X 0 x := by
  rw [correction_zero,map_zero,subdivision_zero,sub_self]

theorem correction_boundary (n : ℕ) (x : Chains X (n+1)) :
    ((integerComplex (singular X)).d (n+2) (n+1)).hom (correction X (n+1) x)=
      x-subdivision X (n+1) x-correction X n (((integerComplex (singular X)).d (n+1) n).hom x) := by
  have h : ((integerComplex (singular X)).d (n+2) (n+1)).hom.comp (correction X (n+1))=
      LinearMap.id-subdivision X (n+1)-
        (correction X n).comp ((integerComplex (singular X)).d (n+1) n).hom := by
    apply SimplicialChains.linearMap_ext
    intro s
    change ((integerComplex (singular X)).d (n+2) (n+1)).hom
      (correction X (n+1) (generator (singular X) s))=_
    rw [correction_generator,← pushforward_boundary]
    change pushforward (evaluation X s) (n+1)
      (VertexTuples.boundary (Vertex.{u} (n+1)) (n+1)
        (VertexTuples.correction (Vertex.{u} (n+1)) (center (n+1)) (n+1) (universal (n+1))))=_
    rw [VertexTuples.correction_boundary]
    simp only [map_sub]
    rw [evaluation_universal,← subdivision_generator,universal_boundary,map_sum,map_sum]
    change _=generator (singular X) s-subdivision X (n+1) (generator (singular X) s)-
      correction X n (((integerComplex (singular X)).d (n+1) n).hom (generator (singular X) s))
    rw [boundary_generator,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,map_zsmul,correction_face]
  exact congrArg (fun f : Chains X (n+1) →ₗ[ℤ] Chains X (n+1) ↦ f x) h

end ANNS.SingularSubdivision
