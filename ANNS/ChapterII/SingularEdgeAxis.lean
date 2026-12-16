module

public import ANNS.ChapterII.SingularEdgeVertex

/-! # ANNS II.3.81. The kernel of the vertical differential records sections, also on disconnected intersections. -/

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


def includePiece (U : ι → Opens X) (t : Fin (m+1) → ι) :
    SmallSingular.singular (meet U t) ⟶ piece U t where
  app a := TypeCat.ofHom (fun s ↦ ⟨(TopCat.toSSet.map (SmallSingular.subsetInclusion X
    (meet U t))).app a s, by
    simp only [intersection,Subfunctor.iInf_obj, Set.mem_iInter]
    intro i
    apply (SmallSingular.mem_inSubset_iff X (sets U (t i)) a _).mpr
    intro y
    exact (s.down.hom y).property i⟩)
  naturality a b g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.map (SmallSingular.subsetInclusion X
      (meet U t))).naturality g) s

theorem section_local [LocallyPathConnectedSpace X] (t : Fin (m+1) → ι)
    (c : Integral.SimplicialCochains.Cochain (piece U t) G 0)
    (hc : Integral.SimplicialCochains.differential (piece U t) G 0 c = 0) :
    IsLocallyConstant (fun x : meet U t ↦ c (vertex t x)) := by
  have : LocallyPathConnectedSpace (meet U t) := (meet U t).isOpen.locallyPathConnectedSpace
  let b := Integral.SimplicialCochains.pullback G (includePiece U t) 0 c
  have hb : Integral.SimplicialCochains.differential (SmallSingular.singular (meet U t))
      G 0 b = 0 := by
    unfold b
    rw [← Integral.SimplicialCochains.pullback_differential,hc,map_zero]
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (show x ∈ pathComponent x from Joined.refl x)]
    with y hy
  obtain ⟨p⟩ := (show Joined x y from hy)
  exact (Integral.AlgebraicTopology.singular_function_path_constant _ G b hb p).symm

theorem embed_surj [LocallyPathConnectedSpace X] (a : Cochain (patches U) G 0 m)
    (ha : differential (patches U) G 0 m a = 0) :
    ∃ c, embed U G m c = a := by
  refine ⟨fun t ↦ ⟨fun x ↦ a t (vertex t x), section_local t (a t) (congrFun ha t)⟩,?_⟩
  funext t s
  exact congrArg (a t) (vertex_point t s)

def axis (U : ι → Opens X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    A (GX X G) U m →ₗ[ℤ] AT U G :=
  (singleLM (Terms (patches U) G) m 0).comp (embed U G m)

theorem axis_injective : Function.Injective (axis U G m) := by
  intro a b h
  apply embed_injective
  have he := congrArg (fun v : AT U G ↦ v m 0) h
  change single (Terms (patches U) G) m 0 (embed U G m a) m 0 = single (Terms (patches U) G) m 0 (embed U G m b) m 0 at he
  rwa [single_same,single_same] at he

theorem axis_d (a : A (GX X G) U m) :
    (K U G).d (axis U G m a) = axis U G (m+1) (d (GX X G) U m a) := by
  change (K U G).d (single (Terms (patches U) G) m 0 (embed U G m a)) =
    single (Terms (patches U) G) (m+1) 0 (embed U G (m+1) _)
  rw [(K U G).d_single,embed_d]
  change _ + single (Terms (patches U) G) m 1 ((-1 : ℤ)^m •
    differential (patches U) G 0 m (embed U G m a)) = _
  rw [embed_closed,smul_zero,single_zero,add_zero]
  rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
