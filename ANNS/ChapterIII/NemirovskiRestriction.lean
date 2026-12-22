module

public import ANNS.ChapterIII.NemirovskiStein

/-! # ANNS III.2.191. Smooth and plurisubharmonic functions on an open submanifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2080000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

open Serre

theorem restrict_near (b : A.Pure n) (U : Opens X) (x : U) {E : Type} (g : X → E) :
    (U : Set X).domRestrict g ∘ ((Atlas.open_pure b U).coord x).symm
      =ᶠ[𝓝 (b.coord x.val x.val)] g ∘ (b.coord x.val).symm :=
  (OnOpen.near b U ((Atlas.open_pure b U).mem x)).fun_comp g

theorem real_open (b : A.Pure n) {l : ℕ∞ω} (x : U) :
    (A.openAtlas U).RealCAt l ((U : Set X).domRestrict ψ) x ↔ A.RealCAt l ψ x.val := by
  let c := Atlas.open_pure b U
  rw [Atlas.realC_iff (c.admitted x) (c.mem x),Atlas.realC_iff (b.admitted x.val) (b.mem x.val)]
  change ContDiffAt ℝ l _ (c.coord x x) ↔ _
  rw [OnOpen.value b U]
  exact ⟨fun h => h.congr_of_eventuallyEq (restrict_near b U x ψ).symm,
    fun h => ContDiffAt.congr_of_eventuallyEq h (restrict_near b U x ψ)⟩

theorem strict_open (b : A.Pure n) (x : U) :
    (A.openAtlas U).StrictPshAt (Plane.ofReal ((U : Set X).domRestrict ψ)) x ↔
      A.StrictPshAt (Plane.ofReal ψ) x.val := by
  let c := Atlas.open_pure b U
  rw [Atlas.strict_chart_iff (c.admitted x) (c.mem x),
    Atlas.strict_chart_iff (b.admitted x.val) (b.mem x.val)]
  change StrictAt _ (c.coord x x) ↔ _
  rw [OnOpen.value b U]
  have e := restrict_near b U x (Plane.ofReal ψ)
  exact ⟨fun h => StrictAt.congr h e,fun h => StrictAt.congr h e.symm⟩

theorem psh_open (b : A.Pure n) (x : U) {v : X → WithBot ℝ}
    (h : A.PshAt v x.val) :
    (A.openAtlas U).PshAt ((U : Set X).domRestrict v) x := by
  let c := Atlas.open_pure b U
  obtain ⟨D,ho,hx,hp⟩ := (Atlas.psh_iff (b.admitted x.val) (b.mem x.val)).mp h
  apply (Atlas.psh_iff (c.admitted x) (c.mem x)).mpr
  obtain ⟨S,e,k,w⟩ := _root_.mem_nhds_iff.mp (restrict_near b U x v)
  have hx' : c.coord x x ∈ D ∩ S := by rw [OnOpen.value b U]; exact ⟨hx,w⟩
  exact ⟨D ∩ S,ho.inter k,hx',(hp.mono inter_subset_left).congr
    (ho.inter k) (fun _ hy => (e hy.2).symm)⟩

theorem ambient_strict [T2Space X] [SecondCountableTopology X] (b : A.Pure n)
    (s : SteinSpace (A.object.restrict U)) :
    ∃ f : X → ℝ, A.RealCOn ∞ f U ∧ A.StrictPshOn (Plane.ofReal f) U := by
  obtain ⟨u,d,p⟩ := strict_on_stein (atlas_stein s)
  let f : X → ℝ := fun z => if h : z ∈ U then u ⟨z,h⟩ else 0
  have e : (U : Set X).domRestrict f = u := funext fun z => dite_eq_left z.property
  refine ⟨f,fun z hz => (real_open b (U:=U) ⟨z,hz⟩).mp ?_,
    fun z hz => (strict_open b (U:=U) ⟨z,hz⟩).mp ?_⟩
  · rw [e]
    exact d _ trivial
  rw [e]
  exact p _ trivial

end ANNS.ChapterIII.Nemirovski
