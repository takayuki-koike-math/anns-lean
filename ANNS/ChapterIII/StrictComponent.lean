module

public import ANNS.ChapterIII.ModificationComplement
public import ANNS.ChapterIII.StrictTransform

/-! # ANNS III.2.70. Characterization of the strict transform as the unique nonexceptional irreducible component. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension


variable {C : Set T.space}

theorem Over.eq_strict (f : Over φ A) (hm : IsComplexManifold T) (hb : AnalyticSubset R B)
    (hi : Components.Irreducible R B) (hn : ¬ B ⊆ A)
    (hc : C ∈ components T (φ.val.base ⁻¹' B))
    (he : ¬ C ⊆ φ.val.base ⁻¹' A) : C = strict φ A B := by
  let U := above φ f.analytic
  let j := incl φ f.analytic
  have ha := analytic_preimage f.analytic φ
  have eq := hc.1.2.1.dense f.source hc.1.1 ha he
  apply Set.Subset.antisymm
  · exact eq.ge.trans (closure_mono (show C \ (φ.val.base ⁻¹' A) ⊆
      φ.val.base ⁻¹' (B \ A) from fun _ h ↦ ⟨hc.1.2.2 h.1,h.2⟩))
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp he
  obtain ⟨w,hw,hc',hg⟩ := Weil.exclusive f.source (analytic_preimage hb φ) hc hz
    (U.isOpen.mem_nhds (show z ∈ U from hz'))
  let p : U := ⟨w,hw⟩
  have hd : (j ≫ φ).val.base ⁻¹' B ⊆ j.val.base ⁻¹' C := by
    apply (f.off_irreducible hb hi hn).identity (example_2_31_i (example_2_3_open hm U))
      (analytic_preimage hb (j ≫ φ)) (analytic_preimage hc.1.1 j)
      (p := p) (hc.1.2.2 hc')
    have h := j.val.base.hom.continuous.continuousAt (x := p)
    exact (h.eventually (setGerm_eq.mp hg)).mono fun _ e ↦ e.mp
  apply closure_minimal _ (analytic_closed hc.1.1)
  rw [← f.off_image B]
  exact image_subset_iff.mpr hd

theorem Over.strict_component (f : Over φ A) (hm : IsComplexManifold T)
    (hb : AnalyticSubset R B) (hi : Components.Irreducible R B) (hn : ¬ B ⊆ A) :
    strict φ A B ∈ components T (φ.val.base ⁻¹' B) := by
  obtain ⟨p,hp,ha⟩ := Set.not_subset.mp hn
  obtain ⟨z,rfl⟩ := f.onto p
  obtain ⟨C,hc,hz⟩ := mem_sUnion.mp ((cover f.source (analytic_preimage hb φ)).ge hp)
  rw [← f.eq_strict hm hb hi hn hc (fun e ↦ ha (e hz))]
  exact hc

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
