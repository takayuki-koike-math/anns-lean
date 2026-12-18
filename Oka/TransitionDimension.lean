module

public import Oka.ShortLinear

/-! Rank of a transition map in a diagram of short exact sequences of vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ShortLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G L : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup L]
variable [Module ℂ E] [Module ℂ F] [Module ℂ G] [Module ℂ L]
variable {a : E →ₗ[ℂ] F} {b : F →ₗ[ℂ] G}


theorem restricted_dimension {t : L →ₗ[ℂ] F} [FiniteDimensional ℂ F]
    (ha : Function.Injective a) (he : Function.Exact a b) (ht : a.range ≤ t.range) :
    Module.finrank ℂ ↥t.range = Module.finrank ℂ E + Module.finrank ℂ ↥(b.comp t).range := by
  let u : E →ₗ[ℂ] ↥t.range := a.codRestrict _ (fun x => ht ⟨x,rfl⟩)
  let v : ↥t.range →ₗ[ℂ] G := b.comp t.range.subtype
  have hu : Function.Injective u := fun _ _ e => ha (congrArg Subtype.val e)
  have hv : Function.Exact u v := by
    intro x
    change b x.val = 0 ↔ _
    rw [he]
    exact exists_congr fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have h : v.range = (b.comp t).range := by
    ext y
    constructor
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
  have q := v.finrank_range_add_finrank_ker
  rw [hv.linearMap_ker_eq,LinearMap.finrank_range_of_inj hu,h,add_comm] at q
  exact q.symm

/-- The image of the middle vertical arrow in two short exact sequences,
given that the left vertical arrow is surjective. The only loss on the right
is the dimension of its kernel. -/
theorem transition_dimension {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module ℂ P] [Module ℂ Q]
    {t : L →ₗ[ℂ] F} {v : L →ₗ[ℂ] P} {w : P →ₗ[ℂ] G} {i : Q →ₗ[ℂ] P}
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ P]
    (s : ShortLinear a b) (ht : a.range ≤ t.range)
    (hv : Function.Surjective v) (hw : ∀ x, b (t x) = w (v x))
    (hi : Function.Injective i) (he : Function.Exact i w) :
    Module.finrank ℂ ↥t.range + Module.finrank ℂ Q =
      Module.finrank ℂ E + Module.finrank ℂ P := by
  have e : (b.comp t).range = w.range := by
    ext x
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hw x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := hv x
      exact ⟨x,hw x⟩
  have h := w.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.finrank_range_of_inj hi] at h
  rw [restricted_dimension s.inj s.exact ht,e,add_assoc,h]

end Oka.Grauert.ShortLinear
