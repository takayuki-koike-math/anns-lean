module

public import ANNS.ChapterIII.StrictFiberLocus

/-! # ANNS III.2.71–72. Recognizing an open chart by its mapping property -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {m r n : ℕ} {Ω : Opens (H m)} {Δ : Opens (H r)} {U : Opens (H (m+r))}

theorem open_chart (h : IsComplexSpace R) (k : IsComplexSpace T)
    (V : Opens R.space) (f : T ⟶ R)
    (hi : ∀ p, f.val.base p ∈ V)
    (hu : ∀ {S : LocRingSpC}, IsComplexSpace S → ∀ g : S ⟶ R,
      (∀ p, g.val.base p ∈ V) → ∃! u : S ⟶ T, u ≫ f = g) :
    LocallyRingedSpace.IsOpenImmersion f.val := by
  let j := inclusion R V
  have he : range f.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr hi
  let b := OpenLift.factor j f he
  have hb : b ≫ j = f := OpenLift.factor_comp j f he
  obtain ⟨q,hq,_⟩ := hu (space_out j h) j (fun p => p.property)
  have h₁ : b ≫ q = 𝟙 T := (hu k f hi).unique
    (by rw [Category.assoc,hq,hb]) (Category.id_comp f)
  have h₂ : q ≫ b = 𝟙 _ := by
    let _ := OpenLift.mono j
    apply (cancel_mono j).mp
    rw [Category.assoc,hb,hq,Category.id_comp]
  let e : T ≅ R.restrict V := ⟨b,q,h₁,h₂⟩
  let _ := iso_open e
  rw [← hb]
  exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (e.hom.val ≫ j.val))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
