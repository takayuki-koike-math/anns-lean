module

public import ANNS.ChapterIII.MarkedVertical

/-! # ANNS III.2.71–72. A single derivative transverse to the contact hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable {z v : A} {δ : FieldDer α}
open SurfaceDescent (cancel_unit)
variable {H E J F K : Ideal B} {s w : B} {g : FieldDer β}

/-- For a hypersurface with equation z, a transverse vector field sends
the ideal D to the next step Q modulo D itself. -/
def Transverse (α : ℂ →+* A) (P D Q : Ideal A) : Prop :=
  ∃ (δ : FieldDer α) (z : A), P = Ideal.span {z} ∧ IsUnit (δ z) ∧
    ∀ a ∈ D, δ a ∈ D ⊔ Q

namespace Transverse

theorem detect [IsLocalRing A] (e : Transverse α P D Q) (hp : P ≠ ⊤)
    (hD : D ≤ maximalIdeal A ^ (n+1) ⊔ P) (hQ : Q ≤ maximalIdeal A ^ n) :
    D ≤ maximalIdeal A ^ (n+1) := by
  obtain ⟨δ,z,rfl,hu,he⟩ := e
  exact lift_ideal (le_maximalIdeal hp (Ideal.mem_span_singleton_self _)) hu he hD hQ

theorem initial [Fintype ι] [IsLocalRing A] (u : Frame α (maximalIdeal A) ι)
    (hz : z ∈ maximalIdeal A) (v : z ∉ maximalIdeal A ^ 2)
    (p : P = Ideal.span {z}) (D : Ideal A) :
    Transverse α P D (diff α D) := by
  have t : ∃ i, IsUnit (u.dir i z) := by
    by_contra! he
    apply v
    apply u.raise (n := 0) (by rw [pow_one]; exact hz)
    intro i
    rw [pow_one]
    exact he i
  obtain ⟨i,hi⟩ := t
  exact ⟨_,z,p,hi,fun _ ha => Ideal.mem_sup_right (deriv_mem ha _)⟩

theorem map (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (v : Transverse α P D Q) :
    Transverse β (Ideal.map e.toRingHom P) (Ideal.map e.toRingHom D)
      (Ideal.map e.toRingHom Q) := by
  obtain ⟨d,z,rfl,hu,t⟩ := v
  let g := d.pull e.symm (inv_scalar e h)
  have he (x : A) : g (e x) = e (d x) := by
    apply e.symm.injective
    dsimp only [g]
    rw [FieldDer.pull_apply,e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨g,e z,by rw [Ideal.map_span,image_singleton]; rfl,by rw [he]; exact hu.map e,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp ha
  rw [← Ideal.map_sup]
  exact (he x).symm ▸ Ideal.mem_map_of_mem e.toRingHom (t x hx)

theorem iff_map (e : A ≃+* B) (h : ∀ c, e (α c) = β c) :
    Transverse β (Ideal.map e.toRingHom P) (Ideal.map e.toRingHom D)
      (Ideal.map e.toRingHom Q) ↔ Transverse α P D Q := by
  refine ⟨fun t => ?_,map e h⟩
  have v := map e.symm (inv_scalar e h) t
  have g : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
    RingHom.ext fun _ => e.symm_apply_apply _
  simpa only [Ideal.map_map,g,Ideal.map_id] using v

end Transverse

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
