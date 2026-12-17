module

public import ANNS.ChapterIII.BundleOpenSections

/-! # ANNS III.2.11. Holomorphic frames on arbitrary open sets -/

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

structure Frame (T : Opens X) where
  basis : ∀ y : T, Module.Basis (Fin r) ℂ (V y.val)
  sections : ∀ j, P.IsSection T (fun y ↦ basis y j)

def localFrame (i : P.I) : P.Frame (P.U i) where
  basis y := (Pi.basisFun ℂ (Fin r)).map (P.frameEquiv i y.val y.property).symm
  sections j := by
    apply (P.section_iff _).mpr
    intro x hx
    have h := P.good_write (i := i) hx (good_const ((Pi.basisFun ℂ (Fin r)) j))
    apply Atlas.RegularAt.congr h
    filter_upwards [(P.U i).isOpen.eventually_mem hx] with z hz
    change z ∈ P.U i at hz
    rw [extend,dite_eq_left hz]
    rfl

namespace Frame

variable {P} {T : Opens X} (e : P.Frame T)

def read (x : X) : V x →ₗ[ℂ] H r :=
  if hx : x ∈ T then (e.basis ⟨x,hx⟩).equivFun.toLinearMap else 0

def write (x : X) : H r →ₗ[ℂ] V x :=
  if hx : x ∈ T then (e.basis ⟨x,hx⟩).equivFun.symm.toLinearMap else 0

theorem write_read (hx : x ∈ T) (v : V x) : e.write x (e.read x v) = v := by
  simp only [write,read,dite_eq_left hx,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem read_write (hx : x ∈ T) (w : H r) : e.read x (e.write x w) = w := by
  simp only [write,read,dite_eq_left hx,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

theorem column (hx : x ∈ T) (i : Fin r) :
    e.write x (Pi.single i 1) = e.basis ⟨x,hx⟩ i := by
  simp [write,hx,Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]

theorem column_good (hx : x ∈ T) (i : Fin r) :
    P.Good (fun z ↦ e.write z (Pi.single i 1)) x := by
  have h := (P.section_iff _).mp (e.sections i) x hx
  apply Atlas.RegularAt.congr h
  filter_upwards [T.isOpen.eventually_mem hx] with y hy
  change y ∈ T at hy
  rw [e.column hy,extend,dite_eq_left hy]

end Frame

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
