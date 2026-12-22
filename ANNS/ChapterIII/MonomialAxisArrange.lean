module

public import ANNS.ChapterIII.MonomialAxisAligned

/-! # ANNS III.2.71–72. Existence of a simultaneous adapted chart in the exact codimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

theorem Axes.align (a : Axes D x) (hx : x ∈ stratum D C) (hr : C.card = r) :
    ∃ m, Nonempty (Aligned D C x m r) := by
  let t : C ≃ Fin r := Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hr)
  let b : C ↪ through D x :=
    ⟨fun i => ⟨i.val,hx _ i.property⟩,fun _ _ h => Subtype.ext (congrArg (fun z : through D x => z.val) h)⟩
  let w := (t.symm.toEmbedding.trans b).trans a.slot
  obtain ⟨m,e,he⟩ := end_block w
  obtain ⟨B,f,o,hf,ho,hp,h⟩ := a.permute e
  let s := a.slot.trans e.symm.toEmbedding
  have hs (i : C) : s (b i) = Fin.natAdd m (t i) := by
    change e.symm (a.slot (b i)) = _
    apply e.symm_apply_eq.mpr
    rw [he]
    change _ = a.slot (b (t.symm (t i)))
    rw [t.symm_apply_apply]
  have eq (q : B) (i : C) : f.val.base q ∈ D i.val ↔ q.val (Fin.natAdd m (t i)) = 0 := by
    rw [← hs]
    exact (h _ q).trans ⟨fun ⟨_,hz⟩ => hz,fun hz => ⟨hx _ i.property,hz⟩⟩
  have hZ (q : B) : f.val.base q ∈ stratum D C ↔ Slice.last m r q.val = 0 := by
    constructor
    · intro hq
      funext j
      obtain ⟨i,rfl⟩ := t.surjective j
      exact (eq q i).mp (hq _ i.property)
    intro e' i hi
    exact (eq q ⟨i,hi⟩).mpr (congrFun e' (t ⟨i,hi⟩))
  exact ⟨m,⟨hx,⟨B,f,hf,o,ho,hp,hZ⟩,s,t,hs,h⟩⟩

theorem Boundary.align (b : Boundary D) (hx : x ∈ stratum D C) (hr : C.card = r) :
    ∃ m, Nonempty (Aligned D C x m r) := (b.charts x).some.align hx hr

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
