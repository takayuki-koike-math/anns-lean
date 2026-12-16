module

public import ANNS.ChapterII.BundleSheafChart

/-! # ANNS II.3.108. Finite local bases and restriction-compatible expansion by basis sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

open scoped Classical
variable {P : Regular B V} {I : Type}

namespace BasisChart
variable (e : BasisChart P U I)

def basis (h : T ≤ U) (i : I) : sec P.sheaf T :=
  e.constantSection h (fun j ↦ if j = i then 1 else 0)

theorem read_basis (h : T ≤ U) (i j : I) :
    e.readMap h (e.basis h i) j = if j = i then 1 else 0 := by
  apply Subtype.ext
  funext x
  rw [basis,read_constant]
  split <;> rfl

variable [Fintype I]

theorem read_surjective (h : T ≤ U) : Function.Surjective (e.readMap h) := by
  intro v
  refine ⟨∑ i, v i • e.basis h i,?_⟩
  funext j
  simp [map_sum,Finset.sum_apply,e.read_basis]

def chart : Chart P.sheaf U I where
  coord h := LinearEquiv.ofBijective (e.readMap h) ⟨e.read_injective h,e.read_surjective h⟩
  res _ _ _ _ := rfl

theorem expansion (h : T ≤ U) (s : sec P.sheaf T) :
    ∑ i, e.readMap h s i • e.basis h i = s := by
  apply e.read_injective h
  funext j
  simp [map_sum,Finset.sum_apply,e.read_basis]

end BasisChart

theorem Framed.finite (hp : Framed P) : Modules.FiniteLocallyFree P.sheaf := by
  apply finite_of_framed
  intro x
  obtain ⟨U,hx,I,hI,⟨e⟩⟩ := hp x
  let := Fintype.ofFinite I
  exact ⟨U,hx,I,hI,⟨e.chart⟩⟩

end ANNS.ChapterII.Ringed.BundleSections
