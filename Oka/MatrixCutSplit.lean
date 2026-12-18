module

public import Oka.MatrixCutTensor

/-! A split finite matrix has saturated image over every regular cut and lifts relations modulo every ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {l : List R}

def Split (A : (I → R) →ₗ[R] (J → R)) : Prop :=
  ∃ g : (J → R) →ₗ[R] (I → R), ∀ x, A (g (A x)) = A x

theorem split_of_free [Finite J] [Module.Free R ((J → R) ⧸ A.range)] : Split A := by
  let q := A.range.mkQ
  obtain ⟨s,hs⟩ := Module.projective_lifting_property q LinearMap.id A.range.mkQ_surjective
  let p : (J → R) →ₗ[R] (J → R) := LinearMap.id - s.comp q
  have t (y : J → R) : p y ∈ A.range := by
    have e : q (s (q y)) = q y := LinearMap.congr_fun hs _
    apply (Submodule.Quotient.mk_eq_zero A.range).mp
    change q (y - s (q y)) = 0
    rw [map_sub,e,sub_self]
  obtain ⟨g,hg⟩ := Module.projective_lifting_property A.rangeRestrict (p.codRestrict A.range t)
    (by rintro ⟨y,x,hx⟩; exact ⟨x,Subtype.ext hx⟩)
  refine ⟨g,fun x => ?_⟩
  have e : A (g (A x)) = p (A x) := congrArg Subtype.val (LinearMap.congr_fun hg (A x))
  have hv : q (A x) = 0 := (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨x,rfl⟩
  rw [e]
  change A x - s (q (A x)) = A x
  rw [hv,map_zero,sub_zero]

theorem Split.lift [Finite J] (s : Split A) (P : Ideal R) : KernelLift P A := by
  obtain ⟨g,hg⟩ := s
  intro x hx
  exact ⟨x - g (A x),by rw [map_sub,hg,sub_self],by rw [sub_sub_cancel]; exact hx.map g⟩

theorem Split.saturated [Finite J] (s : Split A) (h : ∀ v, t*v ∈ P → v ∈ P) :
    Saturated P A t := by
  obtain ⟨g,hg⟩ := s
  rintro x ⟨v,hv⟩
  have e := hv.map (LinearMap.id - A.comp g)
  change Inside P ((t • x - A v) - A (g (t • x - A v))) at e
  rw [map_sub,map_sub,hg,sub_sub_sub_cancel_right,map_smul,map_smul,← smul_sub] at e
  exact ⟨g x,e.principal h⟩

theorem split_iff_lift [Finite I] [Finite J] [IsLocalRing R] :
    Split A ↔ KernelLift (maximalIdeal R) A := by
  refine ⟨fun s => s.lift _,fun e => ?_⟩
  have := e.free
  exact split_of_free
end Oka.Grauert.Perfect
