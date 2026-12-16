module

public import ANNS.ChapterII.SingularOneInjective

/-! # ANNS II.3.81, II.3.85. A restriction with zero loop periods admits a potential, component by component. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


def Vanishing (V : Opens X) (z : SingularCohomology X G 1) : Prop :=
  ∀ {x : X} (p : Path x x), Set.range p ⊆ V → loopValue p G z = 0

theorem vanishing_chart (hu : iSup U = ⊤) (z : Hc (GX X G) U 1) (i : ι) :
    Vanishing (U i) (SingularEdge.toSingular hu G 1 z) := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨c,hc⟩ := representative (SingularEdge.toSingular hu G 1 (cl a ha))
  obtain ⟨v,_,hp⟩ := path_potentials hu a ha c hc.symm
  intro x p h
  rw [← hc,loopValue_class,hp i p h,sub_self]

theorem diff_local_path (c : SingularCycles X G) {V : Opens X} (h : Vanishing V (singularClass c))
    {u v x y : X} (p : Path u x) (q : Path v y) (γ : Path x y) (e : u = v)
    (hp : Set.range p ⊆ V) (hq : Set.range q ⊆ V) (hg : Set.range γ ⊆ V) :
    c.val (pathSimplex γ) = c.val (pathSimplex q) - c.val (pathSimplex p) := by
  subst v
  have E := h ((p.trans γ).trans q.symm) (by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact Set.union_subset (Set.union_subset hp hg) hq)
  rw [loopValue_class,← reduced_path,Hurewicz.edge_trans,Hurewicz.edge_trans,Hurewicz.edge_symm,
    map_add,map_add,map_neg,reduced_path,reduced_path,reduced_path,← sub_eq_add_neg] at E
  rw [← sub_eq_zero.mp E,add_sub_cancel_left]

theorem path_primitive_on (c : SingularCycles X G) (V : Opens X) (h : Vanishing V (singularClass c)) :
    ∃ v : X → G, ∀ {x y : X} (p : Path x y), Set.range p ⊆ V →
      c.val (pathSimplex p) = v x - v y := by
  classical
  choose root hr using (ZerothHomotopy.mk_surjective (X := V))
  have j (x : V) : Joined (root (ZerothHomotopy.mk x)) x :=
    Quotient.exact (hr (ZerothHomotopy.mk x))
  let p (x : V) := (j x).somePath.map continuous_subtypeVal
  have hp (x : V) : Set.range (p x) ⊆ V := by
    rintro _ ⟨t,rfl⟩
    exact ((j x).somePath t).property
  refine ⟨fun x ↦ if hx : x ∈ V then -c.val (pathSimplex (p ⟨x,hx⟩)) else 0,?_⟩
  intro x y γ hy
  have hx : x ∈ V := hy (show x ∈ Set.range γ from ⟨0,γ.source⟩)
  have hy' : y ∈ V := hy (show y ∈ Set.range γ from ⟨1,γ.target⟩)
  let q : Path (⟨x,hx⟩ : V) ⟨y,hy'⟩ :=
    ⟨⟨fun t ↦ ⟨γ t,hy ⟨t,rfl⟩⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩
  simp only [dite_eq_left hx,dite_eq_left hy',neg_sub_neg]
  exact diff_local_path c h (p ⟨x,hx⟩) (p ⟨y,hy'⟩) γ
    (congrArg (fun a ↦ (root a).val) (ZerothHomotopy.sound q)) (hp _) (hp _) hy

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
