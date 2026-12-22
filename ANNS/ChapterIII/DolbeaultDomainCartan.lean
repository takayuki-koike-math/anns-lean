module

public import ANNS.ChapterIII.CartanDomainNumber
public import ANNS.ChapterIII.BundleCoherence
public import ANNS.ChapterIII.DomainComparison

/-! # ANNS III.2.117. Cartan B for the ANNS bundle sheaf on a holomorphically convex domain -/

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

namespace Domains
open Coherence
set_option backward.defeqAttrib.useBackward true

open Oka.Stein

variable {A : Functions X} {R : RingSheaf X} (e : R ≅ A.R)

def componentEquiv (U : Opens X) : Coeff R U ≃+* Coeff A.R U :=
  RingEquiv.ofBijective (Oka.Stein.ringPart (A := A) e.hom U)
    ((ConcreteCategory.isIso_iff_bijective (e.hom.hom.app (Opposite.op U))).mp inferInstance)

def identify : Thickening R A where
  π := e.hom
  comm := by
    intro U a b
    apply (componentEquiv e U).injective
    apply A.ext
    intro x
    rw [map_mul,map_mul,map_mul,map_mul,mul_comm]
  onto := fun a _ hp ↦ by
    obtain ⟨b,hb⟩ := (componentEquiv e _).surjective a
    exact ⟨_,le_rfl,hp,b,hb.trans (Oka.Transfer.ρ_id a).symm⟩
  finite := by
    intro p
    refine ⟨⊤,trivial,Empty,inferInstance,fun _ ↦ 0,fun _ ↦ map_zero _,?_⟩
    intro W i b hb x hx
    have h : b = 0 := (map_eq_zero_iff _ (componentEquiv e W).injective).mp hb
    exact ⟨W,le_rfl,hx,fun _ ↦ 0,by rw [h,map_zero]; simp⟩
  nil := by
    intro p
    refine ⟨⊤,trivial,1,?_⟩
    intro W i b hb
    have h : b = 0 := (map_eq_zero_iff _ (componentEquiv e W).injective).mp hb
    exact mul_eq_zero_of_right _ h

theorem on_domain {Ω : Opens (H n)} (h : Cartan.DomainConvex Ω)
    {M : SheafOfModules.{0} (Atlas.domain Ω).scalarSheaf} (hm : Coherent M) :
    Cartan.PositiveVanishing M := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  exact (Cartan.ab (identify (A := manifold (H n) Ω) (Atlas.modelIso Ω).symm)
    (Cartan.domain_stein h) hm).2

end Domains

end ANNS.ChapterIII.ComplexGeometry
