module

public import ANNS.ChapterIII.SurfaceFrameLeibniz

/-! # ANNS III.2.71–72. Transport of frames and Jacobian ideals by a complex ring equivalence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

namespace FieldDer

def pull (D : FieldDer β) (e : A ≃+* B) (h : ∀ c, e (α c) = β c) : FieldDer α where
  op := e.symm.toRingHom.toAddMonoidHom.comp
    (D.op.comp e.toRingHom.toAddMonoidHom)
  leibniz := by
    intro u v
    change e.symm (D (e (u*v))) = u * e.symm (D (e v)) + v * e.symm (D (e u))
    rw [map_mul,D.mul,map_add,map_mul,map_mul,e.symm_apply_apply,e.symm_apply_apply]
  constant := by
    intro c
    change e.symm (D (e (α c))) = 0
    rw [h,D.constant,map_zero]

theorem pull_apply (D : FieldDer β) (e : A ≃+* B) (h : ∀ c, e (α c) = β c)
    (z : A) : e (D.pull e h z) = D (e z) := e.apply_symm_apply _

end FieldDer

theorem inv_scalar (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (c : ℂ) :
    e.symm (β c) = α c := by rw [← h,e.symm_apply_apply]

theorem jac_map (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (z : A) :
    Ideal.map e.toRingHom (jac α z) = jac β (e z) := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (jac_le (equation β (e z)) ?_)
    intro D
    change e (D z) ∈ jac β (e z)
    have hd := differential (D.pull e.symm (inv_scalar e h)) (e z)
    change e (D (e.symm (e z))) ∈ jac β (e z) at hd
    rwa [e.symm_apply_apply] at hd
  apply jac_le (Ideal.mem_map_of_mem e.toRingHom (equation α z))
  intro D
  change D (e z) ∈ Ideal.map e.toRingHom (jac α z)
  rw [← D.pull_apply e h z]
  exact Ideal.mem_map_of_mem e.toRingHom (differential (D.pull e h) z)

def Partials.pull (d : Partials β s t) (e : A ≃+* B) (h : ∀ c, e (α c) = β c) :
    Partials α (e.symm s) (e.symm t) where
  dx := d.dx.pull e h
  dy := d.dy.pull e h
  xx := by apply e.injective; rw [FieldDer.pull_apply,e.apply_symm_apply,d.xx,map_one]
  xy := by apply e.injective; rw [FieldDer.pull_apply,e.apply_symm_apply,d.xy,map_zero]
  yx := by apply e.injective; rw [FieldDer.pull_apply,e.apply_symm_apply,d.yx,map_zero]
  yy := by apply e.injective; rw [FieldDer.pull_apply,e.apply_symm_apply,d.yy,map_one]

theorem HasFrame.pull [IsLocalRing A] [IsLocalRing B] (hf : HasFrame β)
    (e : A ≃+* B) (h : ∀ c, e (α c) = β c) : HasFrame α := by
  obtain ⟨s,t,he,⟨d⟩⟩ := hf
  refine ⟨_,_,?_,⟨d.pull e h⟩⟩
  rw [← map_maximalIdeal_of_surjective e.symm.toRingHom e.symm.surjective,he,
    Ideal.map_span,image_insert_eq,image_singleton]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
