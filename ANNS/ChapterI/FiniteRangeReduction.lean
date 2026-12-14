module

public import ANNS.ChapterI.ExactFiniteDimensional

/-! # A finite range criterion for restriction through a Mayer–Vietoris sequence

First record the finite-dimensional images on the two larger pieces.
Only the kernel of that record needs to be controlled after shrinking.
-/

@[expose] public section
noncomputable section

namespace ANNS.FiniteRangeReduction

variable {K X Y Z P Q : Type*} [Field K]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup P] [AddCommGroup Q]
    [Module K X] [Module K Y] [Module K Z] [Module K P] [Module K Q]

theorem of_range_le (f : X →ₗ[K] Y) (S : Submodule K Y) [FiniteDimensional K S]
    (h : ∀ x, f x ∈ S) : FiniteDimensional K f.range := by
  have hle : f.range ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact h x
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem on_kernel (f : X →ₗ[K] Y) (a : X →ₗ[K] P) (b : X →ₗ[K] Q) (S : Submodule K Y)
    [FiniteDimensional K a.range] [FiniteDimensional K b.range] [FiniteDimensional K S]
    (h : ∀ x, a x=0 → b x=0 → f x ∈ S) : FiniteDimensional K f.range := by
  let g := a.rangeRestrict.prod b.rangeRestrict
  obtain ⟨i,hi⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  apply of_range_le f (S ⊔ (f.comp i).range)
  intro x
  let u := i (g.rangeRestrict x)
  have hu : g u=g x := congrArg Subtype.val (LinearMap.congr_fun hi (g.rangeRestrict x))
  have hu₁ : a u=a x := congrArg (fun y : a.range × b.range ↦ y.1.val) hu
  have hu₂ : b u=b x := congrArg (fun y : a.range × b.range ↦ y.2.val) hu
  refine Submodule.mem_sup.mpr ⟨f (x-u),h _ (by rw [map_sub,hu₁,sub_self])
    (by rw [map_sub,hu₂,sub_self]),f u,⟨g.rangeRestrict x,rfl⟩,?_⟩
  rw [map_sub,sub_add_cancel]

theorem postcomp (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) [FiniteDimensional K f.range] :
    FiniteDimensional K (g.comp f).range :=
  of_range_le _ (g.comp f.range.subtype).range (fun x ↦ ⟨f.rangeRestrict x,rfl⟩)

end ANNS.FiniteRangeReduction
