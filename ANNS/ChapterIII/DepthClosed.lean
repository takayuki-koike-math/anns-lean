module

public import ANNS.ChapterIII.DepthNumber

/-! # ANNS III.2.71–72. The intrinsic branch count equals the ambient count for a closed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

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

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

variable (K : DefiningIdeal R) (p : K.base)

theorem image_component (h : IsComplexSpace R) (k : IsComplexSpace K.object)
    (hf : LocallyFinitelyGenerated K.asModule) (E : Set K.base)
    (a : Component K.object p ⊤ (setGerm K.object p E)) :
    Component R p.val (setGerm R p.val K.support) (setGerm R p.val (K.j '' E)) := by
  refine ⟨closed_irreducible K p E h k hf a.1,?_,?_⟩
  · exact set_le.mpr (Eventually.of_forall fun _ ⟨z,_,e⟩ => e ▸ z.property)
  intro Z hi hs he
  obtain ⟨F,rfl⟩ := Branches.representative Z
  have hb := trace_irreducible K p F h k hs hi
  rw [← closed_trace K p F hs] at he ⊢
  exact (closed_le K).mpr (a.2.2 _ hb le_top ((closed_le K).mp he))

theorem count_closed (h : IsComplexSpace R) (k : IsComplexSpace K.object)
    (hf : LocallyFinitelyGenerated K.asModule) :
    count K.object p = (branches R p.val (setGerm R p.val K.support)).ncard := by
  apply number_by_sets (R := K.object) (T := R) (x := p) (y := p.val) (fun E => K.j '' E)
  · intro E F
    rw [le_antisymm_iff,le_antisymm_iff,closed_le K,closed_le K]
  · exact image_component K p h k hf
  intro F hF
  exact ⟨_,trace_component K p h k hf hF,closed_trace K p F hF.2.1⟩

theorem count_vanishing (h : IsComplexSpace R) (ha : AnalyticSubset R W)
    (z : (vanishing R W).base) :
    count (vanishing R W).object z = (branches R z.val (setGerm R z.val W)).ncard := by
  have e := count_closed (vanishing R W) z h (Reduction.canonical h ha).2.1
    (theorem_2_163 h ha).1
  exact e.trans (congrArg (fun B => (branches R z.val (setGerm R z.val B)).ncard)
    (support_vanishing ha))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
