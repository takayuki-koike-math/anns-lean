module

public import ANNSUedaBridge.GermPrimitive

/-! # ANNS IV.6.15. Detecting boundaries on a fixed cover by an injective map on H¹ -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace RossiTest
attribute [local instance] has_ext
variable {X : TopCat.{0}} {I : Type} {F G : AbSheaf X} {W : I → Opens X}

/-- Only injectivity in degree one is used. Neither acyclicity of the covering
nor surjectivity on sections of the target sheaf is required. -/
theorem detect (φ : F ⟶ G) (inj : Injective (Sheaf.H.map φ 1))
    (cov : iSup W = ⊤) (a : A F W 1) (ha : d F W 1 a = 0)
    (b : A F W 0) (hb : cm W φ 1 (a - d F W 0 b) = 0) :
    ∃ v : A F W 0, d F W 0 v = a := by
  apply (cl_zero_iff a ha).mp
  apply degree_one_inj F cov
  apply inj
  rw [map_zero,map_zero,← kappa_natural,cl_cm]
  rw [← map_zero (kappa G 1 cov)]
  apply congrArg
  apply (cl_zero_iff _ _).mpr
  refine ⟨cm W φ 0 b,?_⟩
  rw [map_sub,← d_cm] at hb
  exact (sub_eq_zero.mp hb).symm

end RossiTest
end
end ANNS.ChapterIV.JetTopology
