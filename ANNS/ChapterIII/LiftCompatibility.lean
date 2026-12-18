module

public import ANNS.ChapterIII.IntermediateChart

/-! # ANNS III.2.36. The lifted sections cut out precisely the second subspace in the first chart -/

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

namespace IteratedQuotient

open LocalCoordinates

variable {S : LocRingSpC}

variable (I : DefiningIdeal R) {D : Opens I.object.space} (p : I.base)

theorem lift_sections (h : LocallyFinitelyGenerated I.asModule) (s : Fin m → Sections I.object.space D)
    (hp : p ∈ D) :
    ∃ (V : Opens R.space) (j : I.pre V ≤ D), p.val ∈ V ∧ ∃ (n : ℕ)
      (f : Fin m → Sections R.space V) (g : Fin n → Sections R.space V),
      (∀ i, I.restriction V (f i) = I.restrict (homOfLE j) (s i)) ∧
      (∀ y (hy : y ∈ V), I.atPoint y =
        Ideal.span (Set.range fun k ↦ QuotientCoherence.germAt R hy (g k))) := by
  obtain ⟨U,rfl⟩ := I.pre_surjective D
  obtain ⟨V,v,hv,n,f,g,hf,hg⟩ := QuotientCoherence.local_presentation I h s
    (U := U) (x := p.val) hp
  exact ⟨V,fun _ hy ↦ v hy,hv,n,f,g,hf,hg⟩

theorem restrict_pull (b : S ⟶ R) (hb : ∀ y : S.space, b.val.base y ∈ V) (j : V ≤ U)
    (s : Sections R.space U) :
    ClosedChart.pull b hb (R.space.presheaf.map (homOfLE j).op s) =
    ClosedChart.pull b (fun y ↦ j (hb y)) s := by
  apply TopCat.Presheaf.section_ext S.space.sheaf ⊤
  intro y _
  refine (ClosedChart.germ_pull b hb _ y).trans
    (Eq.trans ?_ (ClosedChart.germ_pull b (fun y ↦ j (hb y)) s y).symm)
  rw [R.space.presheaf.germ_res_apply]

variable (H : DefiningIdeal S) (a : S ⟶ R) (b : H.object ⟶ I.object)
    (ha : ∀ y : S.space, a.val.base y ∈ V)
    (hb : ∀ y : H.object.space, b.val.base y ∈ I.pre V)

theorem compatibility (e : b ≫ I.inclusionMap = H.inclusionMap ≫ a)
    (j : I.pre V ≤ D) (f : Sections R.space V) (s : Sections I.object.space D)
    (hf : I.restriction V f = I.restrict (homOfLE j) s) :
    H.restriction ⊤ (ClosedChart.pull a ha f) = ClosedChart.pull b (fun y ↦ j (hb y)) s := by
  refine (pull_local H.inclusionMap a ha f).trans ?_
  refine (pull_congr _ _ e.symm _ hb f).trans ?_
  refine (pull_app b I.inclusionMap hb f).trans ?_
  change ClosedChart.pull (R := I.object) b hb (I.restriction V f) = _
  rw [hf]
  exact restrict_pull b hb j s

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
