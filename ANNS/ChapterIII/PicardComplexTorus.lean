module

public import ANNS.ChapterIII.PicardGroupLaw
public import ANNS.ChapterIII.PicardQuotientAtlas

/-! # ANNS III.2.138. The quotient manifold, canonical structure and the group before taking a small model -/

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


variable {G : Type*} [AddCommGroup G] (p : G ≃+ V ⧸ L)

/-- The group G is given its charts via the specified additive identification p.
The quotient carries the quotient topology of the complex module topology on V. -/
def IsTorus (n : ℕ) : Prop :=
  let _ := moduleTopology ℂ V
  ∃ a : Atlas (V ⧸ L), CompactSpace (V ⧸ L) ∧ IsComplexManifold a.object ∧ PureDim a.object n ∧
    (∃ f : V ≃ₗ[ℂ] H n, Lattice L f) ∧
    ∀ (k : ℕ) (f : V ≃ₗ[ℂ] H k) (hf : Lattice L f),
      a.Equivalent (quotientAtlas L f hf) ∧
      ∀ (v : G → ℂ) (z : H k),
        a.Good (v ∘ p.symm) (projection L f z) ↔ AnalyticAt ℂ (v ∘ p.symm ∘ projection L f) z

theorem isTorus (h : Lattice L e) (p : G ≃+ V ⧸ L) : IsTorus L p n := by
  let _ := moduleTopology ℂ V
  obtain ⟨hm,hd,hc⟩ := manifold L e h
  refine ⟨quotientAtlas L e h,hc,hm,hd,⟨e,h⟩,fun k f hf => ?_⟩
  have he := change_basis L e h f hf
  exact ⟨he,fun v z => he.good.trans (good_iff (cover L f hf) (v ∘ p.symm) z)⟩

@[instance_reducible] def topology : TopologicalSpace G :=
  let _ := moduleTopology ℂ V
  TopologicalSpace.induced p inferInstance

def quotientHomeo :
    let _ := moduleTopology ℂ V
    let _ := topology L p
    G ≃ₜ V ⧸ L := by
  let _ := moduleTopology ℂ V
  let _ := topology L p
  exact { p.toEquiv with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr
      (by
        change Continuous (fun x : V ⧸ L => p (p.symm x))
        simp only [AddEquiv.apply_symm_apply]
        exact continuous_id) }

theorem IsTorus.compact {d : ℕ} (h : IsTorus L p d) :
    let _ := topology L p
    CompactSpace G := by
  let _ := moduleTopology ℂ V
  let _ := topology L p
  obtain ⟨_,hc,_⟩ := h
  exact (quotientHomeo L p).symm.compactSpace

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
