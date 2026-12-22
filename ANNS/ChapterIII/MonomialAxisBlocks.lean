module

public import ANNS.ChapterIII.MonomialAxisRecenter

/-! # ANNS III.2.71–72. Moving prescribed distinct coordinates to a final block -/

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

theorem end_block (w : Fin r ↪ Fin n) :
    ∃ (m : ℕ) (e : Fin (m+r) ≃ Fin n), ∀ j, e (Fin.natAdd m j) = w j := by
  let p := fun k => k ∈ Set.range w
  let m := Fintype.card {k // ¬p k}
  let l : Fin m ≃ {k // ¬p k} := (Fintype.equivFin _).symm
  let d : Fin r ≃ {k // p k} := Equiv.ofInjective w w.injective
  let e : Fin (m+r) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr l d).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl p)))
  refine ⟨m,e,?_⟩
  intro j
  simp only [e,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem separate (i : Fin m) (j : Fin r) : i.castAdd r ≠ Fin.natAdd m j := by
  intro h
  have he := congrArg (fun k : Fin (m+r) => finSumFinEquiv.symm k) h
  simp only [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd] at he
  contradiction

theorem first_block {j : Fin (m+r)} (h : ∀ i : Fin r, j ≠ Fin.natAdd m i) :
    ∃ k : Fin m, j = k.castAdd r := by
  revert h
  refine Fin.addCases ?_ ?_ j
  · exact fun i _ => ⟨i,rfl⟩
  exact fun i hi => False.elim (hi i rfl)

theorem Axes.permute (a : Axes D x) (e : Fin n ≃ Fin a.dim) :
    ∃ (B : Opens (H n)) (f : model B ⟶ R) (o : B),
      LocallyRingedSpace.IsOpenImmersion f.val ∧ o.val = 0 ∧ f.val.base o = x ∧
      ∀ i (q : B), f.val.base q ∈ D i ↔ ∃ h : x ∈ D i, q.val (e.symm (a.slot ⟨i,h⟩)) = 0 := by
  obtain ⟨B,g,o,hg,hz,he,_,eq⟩ :=
    reframe a.p e (A := fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine ⟨B,g ≫ a.map,o,inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
    (g.val ≫ a.map.val)),hz,(congrArg a.map.val.base he).trans a.here,?_⟩
  intro i q
  refine (a.plane i (g.val.base q)).trans (exists_congr fun _ => ?_)
  rw [eq,a.zero,Pi.zero_apply,add_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
