module

public import ANNS.ChapterIII.MonomialAxisOpen

/-! # ANNS III.2.71–72. Shrinking at a prescribed point with recentering and permutation -/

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

theorem reframe (p : Ω) (e : Fin n ≃ Fin m) {A : Ω → Prop}
    (ha : ∀ᶠ q in 𝓝 p, A q) :
    ∃ (B : Opens (H n)) (f : model B ⟶ model Ω) (o : B),
      LocallyRingedSpace.IsOpenImmersion f.val ∧ o.val = 0 ∧ f.val.base o = p ∧
      (∀ q : B, A (f.val.base q)) ∧
      ∀ (q : B) i, (show Ω from f.val.base q).val i = q.val (e.symm i) + p.val i := by
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp (show {q : Ω | A q} ∈ 𝓝 p from ha)
  let B : Opens (H n) := ⟨shift e p.val ⁻¹' (Subtype.val '' W),
    ((Ω.isOpen.isOpenMap_subtypeVal) _ ho).preimage (shift_continuous e p.val)⟩
  have he : shift e p.val 0 = p.val := by funext i; simp [shift]
  have h (q : B) : shift e p.val q.val ∈ Ω := by
    obtain ⟨z,_,hz⟩ := q.property
    rw [← hz]
    exact z.property
  let o : B := ⟨0,p,hp,he.symm⟩
  refine ⟨B,chartMap e p.val h,o,chartMap_open e p.val h,rfl,
    Subtype.ext ((chartMap_base e p.val h o).trans he),?_,fun q i =>
    congrFun (chartMap_base e p.val h q) i⟩
  intro q
  obtain ⟨z,hz,hq⟩ := q.property
  have eq : (chartMap e p.val h).val.base q = z :=
    Subtype.ext ((chartMap_base e p.val h q).trans hq.symm)
  rw [eq]
  exact hw hz

theorem reindex (Ω : Opens (H m)) (e : Fin n ≃ Fin m) :
    ∃ (B : Opens (H n)) (f : model B ⟶ model Ω),
      LocallyRingedSpace.IsOpenImmersion f.val ∧ Function.Surjective f.val.base ∧
      ∀ (q : B) i, (show Ω from f.val.base q).val i = q.val (e.symm i) := by
  let B : Opens (H n) :=
    ⟨shift e 0 ⁻¹' Ω,Ω.isOpen.preimage (shift_continuous e 0)⟩
  have h (q : B) : shift e 0 q.val ∈ Ω := q.property
  refine ⟨B,chartMap e 0 h,chartMap_open e 0 h,?_,?_⟩
  · intro p
    let z : Ω := p
    let q : B := ⟨unshift e 0 z.val,show shift e 0 (unshift e 0 z.val) ∈ Ω by
      rw [shift_unshift]; exact z.property⟩
    exact ⟨q,Subtype.ext ((chartMap_base e 0 h q).trans (shift_unshift e 0 z.val))⟩
  intro q i
  rw [chartMap_base]
  simp [shift]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
