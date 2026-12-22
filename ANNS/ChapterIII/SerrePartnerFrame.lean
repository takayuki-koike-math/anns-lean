module

public import ANNS.ChapterIII.SerreBundleDuality

/-! # ANNS III.2.121. Holomorphic dual bases on arbitrary open frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

def basis (F : P.Frame U) (x : U) : Module.Basis (Fin r) ℂ (W x.val) :=
  ((F.basis x).dualBasis).map (B.pairing x.val).symm

theorem basis_pair (F : P.Frame U) (hx : x ∈ U) (i : Fin r) (v : V x) :
    B.pair x (B.basis F ⟨x,hx⟩ i) v = F.read x v i := by
  change B.pairing x (B.basis F ⟨x,hx⟩ i) v = _
  rw [basis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,Module.Basis.dualBasis_apply,
    Frame.read,dite_eq_left hx]
  rfl

theorem basis_hol (F : P.Frame U) (k : Fin r) :
    Q.IsSection U (fun x ↦ B.basis F x k) := by
  apply (Q.section_iff _).mpr
  intro x hx
  obtain ⟨i,j,hi,hj,e⟩ := B.local_pair x
  apply (Q.good_iff (i := j) hj).mpr
  apply good_pi.mpr
  intro l
  have hg := (F.good_iff hx).mp (P.good_write (i := i) hi
    (good_const (Pi.single l (1:ℂ))))
  apply (good_pi.mp hg k).congr
  filter_upwards [U.isOpen.eventually_mem hx,(P.U i).isOpen.eventually_mem hi,
    (Q.U j).isOpen.eventually_mem hj] with y hy hi' hj'
  change y ∈ U at hy
  rw [extend,dite_eq_left hy,← B.basis_pair F hy,← e y hi' hj',P.read_write hi']
  simp

def frame (F : P.Frame U) : Q.Frame U where
  basis := B.basis F
  sections := B.basis_hol F

theorem frame_write (F : P.Frame U) (hx : x ∈ U) (i : Fin r) (v : V x) :
    B.pair x ((B.frame F).write x (Pi.single i 1)) v = F.read x v i := by
  rw [(B.frame F).column hx]
  exact B.basis_pair F hx i v

theorem frame_read (F : P.Frame U) (hx : x ∈ U) (w : W x) (i : Fin r) :
    (B.frame F).read x w i = B.pair x w (F.write x (Pi.single i 1)) := by
  rw [Frame.read,dite_eq_left hx,F.column hx]
  simp only [frame,basis,LinearEquiv.coe_coe,Module.Basis.equivFun_apply,
    Module.Basis.map_repr]
  exact Module.Basis.dualBasis_repr _ (B.pair x w) i

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
