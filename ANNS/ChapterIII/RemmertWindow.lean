module

public import Oka.ForsterSteinCriterion
public import Oka.AnalyticSpaceSteinFactorization
public import Oka.ConvexLocalExistence
public import Oka.SteinFactorReduction
public import Oka.ConvexReduction

/-! # ANNS III.2.184. Proper local maps defined by sections before reduction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

open Set Filter
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer Oka.Stein
open scoped Topology
variable {X Y Z : AnalyticSpace} {I : Type} [Fintype I]
variable {p : X} {U : Opens X} {L : Set X}
variable (H : Forster.HolomorphicallyConvex X)

include H in
theorem reduced_convex : Convexity.Convex X.A :=
  fun K c => (H K c).of_isClosed_subset (X.A.hull_closed K)
    (fun _ t a r l => t (X.T.map ⊤ a) r l)

/-- Separate the compact boundary from the chosen point by a finite
    tuple of sections of the original, possibly nonreduced, space. -/
theorem separate_boundary (k : IsCompact L) (i : Forster.hull X {p} ⊆ interior L) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Coeff X.R ⊤),
      ∀ y ∈ L \ interior L, (Coordinates.morphism s).base y ≠
        (Coordinates.morphism s).base p := by
  let W (a : Coeff X.R ⊤) := {y | Forster.value a y ≠ Forster.value a p}
  have o (a) : IsOpen (W a) :=
    (isClosed_eq (X.A.continuous (X.T.map ⊤ a))
      (continuous_const (y := Forster.value a p))).isOpen_compl
  have t : L \ interior L ⊆ ⋃ a, W a := by
    intro y hy
    by_contra h
    apply hy.2
    apply i
    intro a r l
    have g : Forster.value a y = Forster.value a p :=
      Classical.byContradiction fun b => h (mem_iUnion.mpr ⟨a,b⟩)
    rw [g]
    exact l _ rfl
  obtain ⟨S,hS⟩ := (k.inter_right (isOpen_interior (s := L)).isClosed_compl).elim_finite_subcover W o t
  refine ⟨S, inferInstance, fun i => i.val,fun y hy g => ?_⟩
  obtain ⟨a,ha,l⟩ := mem_iUnion₂.mp (hS hy)
  exact l ((SteinModel.coordinate_test _ y p).mp g ⟨a,ha⟩)

include H in
theorem around (p : X) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Coeff X.R ⊤)
      (U : Opens X) (D : Opens (Coordinates.space I)) (L : Set X),
      p ∈ U ∧ IsCompact L ∧ (U : Set X) = L ∩ (Coordinates.morphism s).base ⁻¹' D := by
  obtain ⟨L,k,i,_⟩ := exists_compact_between (H {p} isCompact_singleton) isOpen_univ
    (subset_univ _)
  obtain ⟨I,u,s,w⟩ := separate_boundary k i
  let g := Coordinates.morphism s
  let D : Opens (Coordinates.space I) := ⟨(g.base '' (L \ interior L))ᶜ,
    ((k.inter_right (isOpen_interior (s := L)).isClosed_compl).image g.base.hom.continuous).isClosed.isOpen_compl⟩
  let U : Opens X := ⟨interior L ∩ g.base ⁻¹' D,
    isOpen_interior.inter (D.isOpen.preimage g.base.hom.continuous)⟩
  refine ⟨I,u,s,U,D,L,⟨i (fun _ _ l => l _ rfl),?_⟩,k,?_⟩
  · rintro ⟨y,hy,e⟩
    exact w y hy e
  ext x
  exact ⟨fun a => ⟨interior_subset a.1,a.2⟩,fun a =>
    ⟨Classical.byContradiction fun l => a.2 ⟨x,⟨a.1,l⟩,rfl⟩,a.2⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

