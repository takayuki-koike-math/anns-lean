module

public import ANNS.ChapterIII.PicardTranslation
public import ANNS.ChapterIII.PicardLatticeBasis
public import Mathlib.Topology.Covering.Quotient

/-! # ANNS III.2.138. Uniformization of the actual quotient with its quotient module topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open ANNS ANNS.ChapterIII.ComplexTangent Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m n : ℕ}
    (L : AddSubgroup V) (e : V ≃ₗ[ℂ] H n)


def projection : H n →+ V ⧸ L :=
  (QuotientAddGroup.mk' L).comp e.symm.toAddEquiv.toAddMonoidHom

theorem projection_onto : Surjective (projection L e) :=
  (QuotientAddGroup.mk'_surjective L).comp e.symm.surjective

theorem mem_kernel (x : H n) : x ∈ (projection L e).ker ↔ e.symm x ∈ L :=
  QuotientAddGroup.eq_zero_iff _

def Lattice : Prop := ∃ b : Module.Basis (Fin (Module.finrank ℝ (H n))) ℝ (H n),
    Submodule.span ℤ (Set.range b) = (projection L e).ker.toIntSubmodule

theorem discrete (h : Lattice L e) : DiscreteTopology (projection L e).ker := by
  obtain ⟨b,hb⟩ := h
  change DiscreteTopology (projection L e).ker.toIntSubmodule
  rw [← hb]
  infer_instance

variable [TopologicalSpace V] [IsModuleTopology ℂ V]

def coordinates : V ≃L[ℂ] H n := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℂ V
  let _ := isModuleTopologyOfFiniteDimensional (𝕜:=ℂ) (E:=H n)
  exact { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

theorem quotient : IsQuotientMap (projection L e) :=
  (QuotientAddGroup.isQuotientMap_mk L).comp (coordinates e).symm.toHomeomorph.isQuotientMap

theorem covering (h : Lattice L e) : IsCoveringMap (projection L e) :=
  ((quotient L e).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (let _ := discrete L e h; DiscreteTopology.isDiscrete)).isCoveringMap

def cover (h : Lattice L e) : AdditiveCovering (H n) (V ⧸ L) where
  projection := projection L e
  local_homeomorph := (covering L e h).isLocalHomeomorph
  surjective := projection_onto L e

theorem compact (h : Lattice L e) : CompactSpace (V ⧸ L) := by
  obtain ⟨b,hb⟩ := h
  let K := closure (ZSpan.fundamentalDomain b)
  have hc : IsCompact K := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  have he : projection L e '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := projection_onto L e y
    obtain ⟨z,hz,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    refine ⟨z +ᵥ x,subset_closure hz,?_⟩
    have h0 : projection L e z.val = 0 := by
      change z.val ∈ (projection L e).ker.toIntSubmodule
      rw [← hb]
      exact z.property
    change projection L e (z.val + x) = _
    rw [map_add,h0,zero_add]
  exact ⟨he ▸ hc.image (quotient L e).continuous⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
