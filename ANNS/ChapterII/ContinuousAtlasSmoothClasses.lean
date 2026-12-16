module

public import ANNS.ChapterII.ContinuousAtlasSmoothGauge
public import ANNS.ChapterII.ContinuousAtlasTensor

/-! # ANNS II.3.87. Classification and smoothing on actual presentations

An isomorphism is a homeomorphism over the base acting by smooth
nonvanishing scalar functions in the local frames on a common refinement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical ContDiff Manifold

namespace ANNS.ChapterII.ContinuousAtlas.Smooth
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SmoothExponentialSequence
attribute [local instance] has_ext

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι κ τ : Type} {U : ι → Opens X}

abbrev Presented (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] :=
  {P : Presentation X ℂˣ ℂ // SmoothTransitions E P.atlas.cocycle}

variable {E}

def Isomorphic (P Q : Presented E X) : Prop :=
  ∃ f : P.val.Total ≃ₜ Q.val.Total, (∀ z, Q.val.projection (f z) = P.val.projection z) ∧
    ∃ D : Change P.val.atlas.cocycle Q.val.atlas.cocycle X,
      P.val.atlas.ActsBy Q.val.atlas f D ∧ SmoothChange E D

theorem isomorphic_iff_change (P Q : Presented E X) :
    Isomorphic P Q ↔ SmoothRelated E P.val.atlas.cocycle Q.val.atlas.cocycle := by
  constructor
  · rintro ⟨f,_,D,ha,hs⟩
    exact ⟨D,P.val.atlas.compatible_of_actsBy Q.val.atlas ha,hs⟩
  · rintro ⟨D,hD,hs⟩
    exact ⟨P.val.atlas.ofChange Q.val.atlas D hD,P.val.atlas.ofChange_over Q.val.atlas D hD,
      D,P.val.atlas.actsBy_ofChange Q.val.atlas D hD,hs⟩

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem isomorphic_iff (P Q : Presented E X) :
    Isomorphic P Q ↔ P.val.atlas.Isomorphic Q.val.atlas :=
  (isomorphic_iff_change P Q).trans ((example_3_87_iso P.property Q.property).trans
    (P.val.atlas.isomorphic_iff Q.val.atlas).symm)

theorem isomorphic_iff_class (P Q : Presented E X) :
    Isomorphic P Q ↔ smoothClass P.property = smoothClass Q.property :=
  (isomorphic_iff_change P Q).trans (smoothClass_eq_iff_smooth P.property Q.property).symm

theorem smoothClass_surjective (z : Hs (units E X) 1) :
    ∃ P : Presented E X, smoothClass P.property = z := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨D,x,rfl⟩ := (global_onto_criterion _ _).mp (global_bijective (units E X) 1).2 z
  obtain ⟨a,ha,rfl⟩ := cl_surj x
  let b := cm D.family (forgetUnits E X) 1 a
  have hb : d (ExponentialSequence.units X) D.family 1 b = 0 := by
    unfold b
    rw [d_cm,ha,map_zero]
  let P : Presented E X := ⟨glue D.total b hb ℂ,smoothData D.total a ha⟩
  refine ⟨P,?_⟩
  apply (forget_bijective E X 0).1
  rw [smoothClass_forget,← kappa_natural,cl_cm]
  change globalMap (ExponentialSequence.units X) 1 (cech (data D.total b hb)) = _
  rw [cech_data,global_apply]

variable (E X)

def iso : Setoid (Presented E X) where
  r := Isomorphic
  iseqv := by
    constructor
    · exact fun P ↦ (isomorphic_iff_class P P).mpr rfl
    · exact fun {P Q} h ↦ (isomorphic_iff_class Q P).mpr ((isomorphic_iff_class P Q).mp h).symm
    · exact fun {P Q R} h k ↦ (isomorphic_iff_class P R).mpr
        (((isomorphic_iff_class P Q).mp h).trans ((isomorphic_iff_class Q R).mp k))

abbrev Classes := Quotient (iso E X)

def classify : Classes E X ≃ Hs (units E X) 1 := by
  let f : Classes E X → Hs (units E X) 1 :=
    Quotient.lift (fun P ↦ smoothClass P.property) (fun P Q h ↦ (isomorphic_iff_class P Q).mp h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun P Q h ↦ Quotient.sound ((isomorphic_iff_class P Q).mpr h)
  · intro z
    obtain ⟨P,hP⟩ := smoothClass_surjective z
    exact ⟨Quotient.mk (iso E X) P,hP⟩

def forgetEquiv : Classes E X ≃ LineClass.Lines X := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  exact ((classify E X).trans (deltaExp E X 0).toEquiv).trans (example_3_86_lines X).symm

variable {E X}

theorem chern_eq [ParacompactSpace X] (P : Presented E X) :
    deltaExp E X 0 (smoothClass P.property) = chern P.val.atlas.cocycle := by
  exact (firstChern_forget E X (smoothClass P.property)).symm.trans
    (congrArg (connectingS (ExponentialSequence.sequence_exact X) 1)
      (smoothClass_forget P.property))

theorem forgetEquiv_apply (P : Presented E X) :
    forgetEquiv E X (Quotient.mk (iso E X) P) = bundleClass P.val := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  apply (example_3_86_lines X).injective
  change example_3_86_lines X ((example_3_86_lines X).symm
    (deltaExp E X 0 (smoothClass P.property))) = _
  rw [Equiv.apply_symm_apply]
  exact chern_eq P

theorem example_3_87_exists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (P : Presentation X ℂˣ ℂ) : ∃ Q : Presented E X, P.atlas.Isomorphic Q.val.atlas := by
  obtain ⟨x,hx⟩ := (forgetEquiv E X).surjective (bundleClass P)
  obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
  rw [forgetEquiv_apply] at hx
  exact ⟨Q,Quotient.exact hx.symm⟩

end ANNS.ChapterII.ContinuousAtlas.Smooth
