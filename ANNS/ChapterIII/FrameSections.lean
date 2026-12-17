module

public import ANNS.ChapterIII.FrameTrivialization

/-! # ANNS III.2.11. Unique expansions over every subopen of a frame -/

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

namespace Frame

variable {P} {T : Opens X} (e : P.Frame T)

open BundleSections ANNS.ChapterII.Ringed.Descent.Frame

def basisChart : BasisChart P.predicate T (Fin r) where
  read := e.read
  write := e.write
  left _ hx := e.write_read hx
  right _ hx := e.read_write hx
  good _ _ hx hf := good_pi.mp ((e.good_iff hx).mp hf)
  constant v _ hx := (e.good_iff hx).mpr ((good_const v).congr
    ((T.isOpen.eventually_mem hx).mono fun _ h ↦ (e.read_write h v).symm))

variable {U : Opens X}

theorem basis_apply (h : U ≤ T) (i : Fin r) (z : U) :
    P.predicate.ev (e.basisChart.basis h i) z = e.basis ⟨z.val,h z.property⟩ i := by
  rw [← e.column (h z.property) i]
  unfold BundleSections.BasisChart.basis BundleSections.BasisChart.constantSection
  refine congrArg (e.write z.val) ?_
  funext j
  simp [Pi.single_apply]

def coord (h : U ≤ T) :
    sec P.sheaf U ≃ₗ[A.functions.ring U] (Fin r → A.functions.ring U) :=
  e.basisChart.chart.coord h

theorem expansion (h : U ≤ T) (f : sec P.sheaf U) :
    ∑ i, e.coord h f i • e.basisChart.basis h i = f := e.basisChart.expansion h f

theorem unique (h : U ≤ T) (f : sec P.sheaf U) :
    ∃! a : Fin r → A.functions.ring U, ∑ i, a i • e.basisChart.basis h i = f := by
  refine ⟨e.coord h f,e.expansion h f,?_⟩
  intro g hg
  rw [← hg]
  change g = e.basisChart.readMap h _
  funext j
  simp [map_sum,Finset.sum_apply,e.basisChart.read_basis]

end Frame

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
