module

public import Oka.BundleMapExact
public import Oka.CoherentMaps

/-! Two canonical short exact sequences of an abelian image and an exactness test for kernel comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open scoped ENat
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
variable {W X Y Z : C}

theorem exact_post (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) [Mono c]
    (h : a ≫ b = 0) {d : X ⟶ Z} (e : b ≫ c = d) (w : a ≫ d = 0) :
    (ShortComplex.mk a b h).Exact ↔ (ShortComplex.mk a d w).Exact := by
  let u : ShortComplex.mk a b h ⟶ ShortComplex.mk a d w :=
    ShortComplex.homMk (𝟙 W) (𝟙 X) c (by simp) (by simpa using e.symm)
  have : Epi u.τ₁ := inferInstanceAs (Epi (𝟙 W))
  have : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 X))
  have : Mono u.τ₃ := inferInstanceAs (Mono c)
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono u

variable (v : X ⟶ Y)

theorem before_zero : kernel.ι v ≫ Abelian.factorThruImage v = 0 := by
  rw [← cancel_mono (Abelian.image.ι v),Category.assoc,Abelian.image.fac,kernel.condition,zero_comp]

abbrev before := ShortComplex.mk _ _ (before_zero v)

abbrev after := ShortComplex.mk _ _
  ((Abelian.image.ι_comp_eq_zero v (cokernel.π v)).mpr (cokernel.condition v))

theorem short_before : (before v).ShortExact := by
  exact ShortComplex.ShortExact.mk'
    ((exact_post _ _ _ (before_zero v) (Abelian.image.fac v) (kernel.condition v)).mpr
      (ShortComplex.exact_kernel v)) (inferInstanceAs (Mono (kernel.ι v)))
    (inferInstanceAs (Epi (Abelian.factorThruImage v)))

theorem short_after : (after v).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π v))
    (inferInstanceAs (Mono (Abelian.image.ι v))) (inferInstanceAs (Epi (cokernel.π v)))

theorem comparison_of_rows (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (s : ((before v).map F).ShortExact) (b : Mono (F.map (Abelian.image.ι v))) :
    IsIso (kernelComparison v F) := by
  have a : Mono (F.map (kernel.ι v)) := s.mono_f
  have p : Mono (kernelComparison v F) := mono_of_mono_fac (kernelComparison_comp_ι v F)
  have l : F.map (kernel.ι v) ≫ F.map v = 0 := by rw [← F.map_comp,kernel.condition,F.map_zero]
  have t := (exact_post _ _ _ ((before v).map F).zero
    (show F.map (Abelian.factorThruImage v) ≫ F.map (Abelian.image.ι v) = F.map v by
      rw [← F.map_comp,Abelian.image.fac]) l).mp s.exact
  have d : Epi (kernelComparison v F) := (ShortComplex.exact_iff_epi_kernel_lift _).mp t
  exact isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.BundleMap
