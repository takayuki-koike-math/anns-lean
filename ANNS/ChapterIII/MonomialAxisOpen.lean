module

public import ANNS.ChapterIII.MonomialAxisShift

/-! # ANNS III.2.71–72. Open immersion criterion for a shift of coordinate indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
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

variable (e : Fin n ≃ Fin m) (v : H m) (h : ∀ z : Δ, shift e v z.val ∈ Ω)

theorem chartMap_factor (hs : IsComplexSpace S) (g : S ⟶ model Ω)
    (hg : ∀ p, unshift e v (show Ω from g.val.base p).val ∈ Δ) :
    ∃! u : S ⟶ model Δ, u ≫ chartMap e v h = g := by
  let s : Fin n → Sections S.space ⊤ :=
    fun i => pull g (coord Ω (e i)) - S.scalar (v (e i))
  have ht (p : S.space) : tuple (R := S) s p ∈ Δ := by
    have he : tuple (R := S) s p = unshift e v (show Ω from g.val.base p).val := by
      funext i
      dsimp only [s,tuple,unshift]
      rw [map_sub,map_sub,base_coord]
      exact congrArg (fun a => _ - a) (scalar_value S p (v (e i)))
    rw [he]
    exact hg p
  obtain ⟨u,hu,_⟩ := Descent.exists_tuple hs s ht
  have hf : u ≫ chartMap e v h = g := by
    apply morphism_ext _ _ hs.noetherian
    intro i
    rw [pull_comp,chartMap_pull,map_add,hu]
    have hc : pull u ((model Δ).scalar (v i)) = S.scalar (v i) := u.property _
    simp only [s,e.apply_symm_apply,hc,sub_add_cancel]
  refine ⟨u,hf,fun a ha => morphism_ext _ _ hs.noetherian ?_⟩
  intro i
  have he : pull (a ≫ chartMap e v h) (coord Ω (e i)) = pull (u ≫ chartMap e v h) (coord Ω (e i)) :=
    congrArg (fun z : S ⟶ model Ω => pull z (coord Ω (e i))) (ha.trans hf.symm)
  rw [pull_comp,pull_comp,chartMap_pull,map_add,map_add,e.symm_apply_apply] at he
  have hc : pull u ((model Δ).scalar (v (e i))) = S.scalar (v (e i)) := u.property _
  have hd : pull a ((model Δ).scalar (v (e i))) = S.scalar (v (e i)) := a.property _
  rw [hc,hd] at he
  exact add_right_cancel he

theorem chartMap_open : LocallyRingedSpace.IsOpenImmersion (chartMap e v h).val := by
  let W : Opens (model Ω).space :=
    ⟨{z : Ω | unshift e v z.val ∈ Δ},
      Δ.isOpen.preimage ((unshift_continuous e v).comp continuous_subtypeVal)⟩
  refine open_chart (example_2_31_i (example_2_3_domain Ω))
    (example_2_31_i (example_2_3_domain Δ)) W _ ?_ (fun hs => chartMap_factor e v h hs)
  intro z
  change unshift e v (show Ω from (chartMap e v h).val.base z).val ∈ Δ
  rw [chartMap_base,unshift_shift]
  exact (show Δ from z).property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
