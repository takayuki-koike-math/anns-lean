module

public import ANNS.ChapterIII.StrictFiberRegion

/-! # ANNS III.2.71–72. Products of charts are open immersions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

variable (b : Block Ω Δ U)

variable (i : model Ω ⟶ R) (j : model Δ ⟶ T)
    [hi : LocallyRingedSpace.IsOpenImmersion i.val] [hj : LocallyRingedSpace.IsOpenImmersion j.val]

theorem Data.equal_enter (h : IsComplexSpace S) {u v : S ⟶ model U}
    (e : u ≫ P.enter b i j = v ≫ P.enter b i j) : u = v := by
  let _ := OpenLift.mono i
  let _ := OpenLift.mono j
  apply b.equal h
  · apply (cancel_mono i).mp
    rw [Category.assoc,Category.assoc,← P.enter_left b i j,← Category.assoc,← Category.assoc,e]
  apply (cancel_mono j).mp
  rw [Category.assoc,Category.assoc,← P.enter_right b i j,← Category.assoc,← Category.assoc,e]

theorem Data.enter_factor (h : IsComplexSpace S) (f : S ⟶ P.obj)
    (hf : ∀ p, f.val.base p ∈ region P i j U) :
    ∃! g : S ⟶ model U, g ≫ P.enter b i j = f := by
  have hl : range (f ≫ P.left).val.base ⊆ range i.val.base := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨u,_,hu,_⟩ := hf p
    exact ⟨u,hu⟩
  have hr : range (f ≫ P.right).val.base ⊆ range j.val.base := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨_,v,_,hv,_⟩ := hf p
    exact ⟨v,hv⟩
  let a := OpenLift.factor i (f ≫ P.left) hl
  let c := OpenLift.factor j (f ≫ P.right) hr
  have ha : a ≫ i = f ≫ P.left := OpenLift.factor_comp _ _ _
  have hc : c ≫ j = f ≫ P.right := OpenLift.factor_comp _ _ _
  have ht (p : S.space) : concat (Ω := Ω) (Δ := Δ) (a.val.base p) (c.val.base p) ∈ U := by
    obtain ⟨u,v,hu,hv,hp⟩ := hf p
    have h₁ : a.val.base p = u := hi.base_open.injective
      ((congrArg (fun r : S ⟶ R => r.val.base p) ha).trans hu.symm)
    have h₂ : c.val.base p = v := hj.base_open.injective
      ((congrArg (fun r : S ⟶ T => r.val.base p) hc).trans hv.symm)
    rwa [h₁,h₂]
  obtain ⟨u,hu,hv⟩ := b.pair h a c ht
  have e : u ≫ P.enter b i j = f := P.ext h
    (by rw [Category.assoc,P.enter_left,← Category.assoc,hu,ha])
    (by rw [Category.assoc,P.enter_right,← Category.assoc,hv,hc])
  exact ⟨u,e,fun v hv => P.equal_enter b i j h (hv.trans e.symm)⟩

theorem Data.enter_open : LocallyRingedSpace.IsOpenImmersion (P.enter b i j).val :=
  open_chart P.complex (example_2_31_i (example_2_3_domain U))
    ⟨_,region_open P i j⟩ _ (P.inside b i j) (fun h => P.enter_factor b i j h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
