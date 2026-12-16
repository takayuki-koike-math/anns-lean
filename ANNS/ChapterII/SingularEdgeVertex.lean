module

public import ANNS.ChapterII.SingularEdgeUnion
public import ANNS.ChapterII.TopologicalComparison

/-! # ANNS II.3.81. Locally constant sections evaluated on the vertices of small singular simplices. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


abbrev patches (U : ι → Opens X) := SmallSingular.inSubset X ∘ sets U
abbrev K (U : ι → Opens X) (G : Type u) [AddCommGroup G] := signedDiagram (patches U) G
abbrev AT (U : ι → Opens X) (G : Type u) [AddCommGroup G] := Ambient (Terms (patches U) G)
abbrev piece (U : ι → Opens X) (t : Fin (q+1) → ι) : SSet := intersection (patches U) t

theorem mem_piece (t : Fin (q+1) → ι) (s : (SmallSingular.singular X) _⦋p⦌) :
    s ∈ (intersection (patches U) t).obj _ ↔ ∀ y, s.down.hom y ∈ meet U t := by
  simp only [intersection, Subfunctor.iInf_obj, Set.mem_iInter, patches, Function.comp_apply,
    SmallSingular.mem_inSubset_iff]
  exact ⟨fun h y i ↦ h i y, fun h i y ↦ h y i⟩

def point (t : Fin (q+1) → ι) (s : piece U t _⦋0⦌) : meet U t :=
  ⟨TopCat.toSSetObj₀Equiv s.val, (mem_piece t s.val).mp s.property (default : SimplexCategory.toTop.obj ⦋0⦌)⟩

def vertex (t : Fin (q+1) → ι) (x : meet U t) : piece U t _⦋0⦌ :=
  ⟨TopCat.toSSetObj₀Equiv.symm x.val,(mem_piece t _).mpr (fun _ ↦ x.property)⟩

theorem point_vertex (t : Fin (q+1) → ι) (x : meet U t) :
    point t (vertex t x) = x := Subtype.ext (TopCat.toSSetObj₀Equiv.apply_symm_apply x.val)

theorem vertex_point (t : Fin (q+1) → ι) (s : piece U t _⦋0⦌) :
    vertex t (point t s) = s := Subtype.ext (TopCat.toSSetObj₀Equiv.symm_apply_apply s.val)

def embed (U : ι → Opens X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    A (GX X G) U m →ₗ[ℤ] Cochain (patches U) G 0 m where
  toFun c t s := (c t).val (point t s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_injective : Function.Injective (embed U G m) := by
  intro a b h
  funext t
  apply Subtype.ext
  funext x
  have he : (a t).val (point t (vertex t x)) = (b t).val (point t (vertex t x)) :=
    congrFun (congrFun h t) (vertex t x)
  rwa [point_vertex] at he

theorem embed_closed (a : A (GX X G) U m) :
    differential (patches U) G 0 m (embed U G m a) = 0 := by
  funext t s
  rw [differential_apply, Integral.SimplicialCochains.differential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  rw [← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  let f : SimplexCategory.toTop.obj ⦋1⦌ → meet U t :=
    fun y ↦ ⟨s.val.down.hom y,(mem_piece t s.val).mp s.property y⟩
  have hf : Continuous f := s.val.down.hom.continuous.subtype_mk _
  have h : IsLocallyConstant (a t).val := (a t).property
  exact (h.comp_continuous hf).apply_eq_of_preconnectedSpace
    (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) default)
    (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) default)

theorem embed_d (a : A (GX X G) U m) :
    embed U G (m+1) (d (GX X G) U m a) =
      Integral.CechSimplicial.coboundary (patches U) G 0 m (embed U G m a) := by
  funext t s
  change eval G (point t s) (OrderedCech.coboundary (GX X G).obj U m a t) = _
  rw [OrderedCech.coboundary_apply, map_sum, Integral.CechSimplicial.coboundary_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,map_zsmul]
  rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
