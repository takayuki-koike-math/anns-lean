module

public import Oka.NormalizeDualCutQuotient
public import Oka.NormalizeConductorResidue

/-! Constructing a transverse dual-number cut from the residue square and an upper conductor generator. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Conductor.DualCut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local notation "ι" => algebraMap R S
variable (C : DualCut R S)

variable (u : (R ⧸ lower R S) ≃+* ℂ) (v : (S ⧸ upper R S) ≃+* DualNumber ℂ)

def ground : R →+* ℂ := u.toRingHom.comp (Ideal.Quotient.mk _)

def above : S →+* DualNumber ℂ := v.toRingHom.comp (Ideal.Quotient.mk _)

theorem ground_ker : RingHom.ker (ground u) = lower R S := by
  ext x
  rw [RingHom.mem_ker]
  change u (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [← map_zero u,u.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

theorem above_ker : RingHom.ker (above v) = upper R S := by
  ext x
  rw [RingHom.mem_ker]
  change v (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [← map_zero v,v.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

variable (σ : ℂ →+* R) (t : ∀ r : R, ∃ c, r - σ c ∈ lower R S)

def scalarEquiv (t : ∀ r : R, ∃ c, r - σ c ∈ lower R S) : ℂ ≃+* ℂ :=
  RingEquiv.ofBijective ((ground u).comp σ) ⟨RingHom.injective _,fun b => by
    obtain ⟨x,h⟩ := u.surjective b
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c,e⟩ := t r
    exact ⟨c,(congrArg u (Ideal.Quotient.eq.mpr e).symm).trans h⟩⟩

theorem regular_generator (a : S) (g : upper R S = Ideal.span {a})
    (k : ∃ b ∈ nonZeroDivisors S, b ∈ upper R S) : a ∈ nonZeroDivisors S := by
  obtain ⟨b,hb,e⟩ := k
  rw [g,Ideal.mem_span_singleton] at e
  obtain ⟨x,rfl⟩ := e
  apply mem_nonZeroDivisors_iff_right.mpr
  intro r p
  exact mem_nonZeroDivisors_iff_right.mp hb r (by rw [← mul_assoc,p,zero_mul])

def ofResidues (t : ∀ r : R, ∃ c, r - σ c ∈ lower R S)
    (j : Function.Injective ι) (d : R) (e : upper R S = Ideal.span {ι d})
    (k : ∃ b ∈ nonZeroDivisors S, b ∈ upper R S)
    (p : ∀ r, v (residue R S r) = (u r,0)) : DualCut R S where
  injective := j
  d := d
  regular := regular_generator _ e k
  principal := e
  base := ground u
  lift := σ.comp (scalarEquiv u σ t).symm.toRingHom
  right := (scalarEquiv u σ t).apply_symm_apply
  jet := above v
  surjective := v.surjective.comp Ideal.Quotient.mk_surjective
  kernel := above_ker v
  constants := fun r => by
    have h := p (Ideal.Quotient.mk _ r)
    rw [residue_mk] at h
    exact h
end Oka.Grauert.Normalize.Conductor.DualCut
