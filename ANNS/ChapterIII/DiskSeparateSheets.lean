module

public import ANNS.ChapterIII.DiskFiniteProjection

/-! # ANNS III.2.88. Isolating one part of a finite projection and decreasing its degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
namespace Piece
variable {P : Piece n} {y : P.Base}

theorem split_finite (hy : y ∈ P.D) {A : Set (H n)}
    (hA : IsOpen A) (hh : ∀ z ∈ P.fiber y, z ∈ A ∨ z ∈ interior Aᶜ) :
    FiniteAt P.π (P.Z ∩ A) y := by
  have h := P.data.finite _ hy
  have sub : Points P.π (P.Z ∩ A) y ⊆ P.fiber y := fun _ hz => ⟨hz.1.1,hz.2⟩
  refine ⟨h.finite.subset sub,?_,?_,fun z hz => h.hol z (sub hz)⟩
  · intro F hF
    have h' : ∀ z ∈ P.fiber y, ∀ᶠ w in 𝓝 z, w ∈ A → F w := by
      intro z hz
      rcases hh z hz with h₁|h₂
      · exact (hF z ⟨⟨hz.1,h₁⟩,hz.2⟩).mono fun _ h _ => h
      filter_upwards [mem_interior_iff_mem_nhds.mp h₂] with w hw ha
      exact (hw ha).elim
    filter_upwards [h.closed h'] with w hw z hz
    exact hw z ⟨hz.1.1,hz.2⟩ hz.1.2
  intro z hz
  exact germ_congr (h.space _ (sub hz)) ((hA.eventually_mem hz.1.2).mono fun _ h =>
    (and_iff_left h).symm)

theorem split_data {D : Set P.Base} {A : Set (H n)} (ho : IsOpen D) (hA : IsOpen A)
    (hi : D ⊆ P.D) (hf : ∀ y ∈ D, ∀ z ∈ P.fiber y, z ∈ A ∨ z ∈ interior Aᶜ)
    (he : ∀ y ∈ D, ∃ z ∈ P.fiber y, z ∈ A) :
    ProjectionData P.π (P.Z ∩ A) D P.d := by
  refine ⟨ho,fun _ h => P.data.analytic _ (hi h),fun y hy => split_finite (hi hy) hA (hf y hy),
    ?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,ha⟩ := he y hy
    exact ⟨z,⟨hz.1,ha⟩,hz.2⟩
  · intro y hy z hz
    have h := P.data.dense y (hi hy) z ⟨hz.1.1,hz.2⟩
    exact (h.and_eventually (hA.eventually_mem hz.1.2)).mono
      fun _ hw => ⟨⟨hw.1.1,hw.2⟩,hw.1.2⟩
  intro y hy z hz
  exact (P.data.sheet y ⟨hi hy.1,hy.2⟩ z ⟨hz.1.1,hz.2⟩).congr
    ((hA.eventually_mem hz.1.2).mono fun _ h => (and_iff_left h).symm)

theorem smaller (hx : x ∈ P.Z) (hd : P.π x ∈ P.D) (hn : ¬P.Single x) :
    ∃ Q : Piece n, Q.Single x ∧ Q.q < P.q ∧
      ∀ᶠ z in 𝓝 x, z ∈ P.Z ↔ z ∈ Q.Z := by
  obtain ⟨S⟩ := (P.data.finite _ hd).separation
  let a : P.fiber (P.π x) := ⟨x,hx,rfl⟩
  let A := S.U a
  have ho : IsOpen A := S.isOpen _
  have ha : x ∈ A := S.mem _
  have hout (z : P.fiber (P.π x)) (hz : z ≠ a) : z.val ∈ interior Aᶜ := by
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((S.isOpen z).mem_nhds (S.mem z))
        (fun w hw h => hz (S.unique z a w hw h)))
  have hsep : ∀ᶠ w in 𝓝 (P.π x), ∀ z ∈ P.fiber w, z ∈ A ∨ z ∈ interior Aᶜ := by
    apply (P.data.finite _ hd).closed
    intro z hz
    by_cases h : (⟨z,hz⟩ : P.fiber (P.π x)) = a
    · exact (ho.eventually_mem (show z ∈ A from (show z = x from congrArg Subtype.val h).symm ▸ ha)).mono fun _ => Or.inl
    exact (isOpen_interior.eventually_mem (hout _ h)).mono fun _ => Or.inr
  have hmulti : ∃ z ∈ P.fiber (P.π x), z ≠ x := by
    by_contra! he
    exact hn ⟨hx,hd,he⟩
  obtain ⟨z,hz,hne⟩ := hmulti
  have hne' : (⟨z,hz⟩ : P.fiber (P.π x)) ≠ a := fun e => hne (congrArg Subtype.val e)
  have hm := P.data.lifts _ hd z hz (isOpen_interior.eventually_mem (hout _ hne'))
  rw [hz.2] at hm
  have ht := P.data.lifts _ hd x ⟨hx,rfl⟩ (ho.eventually_mem ha)
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp
    ((P.data.base.eventually_mem hd).and (hsep.and (ht.and hm)))
  let D := ball (P.π x) r
  have hD : ProjectionData P.π (P.Z ∩ A) D P.d :=
    split_data (P := P) isOpen_ball ho (fun _ h => (hi h).1)
      (fun _ h => (hi h).2.1) (fun _ h => (hi h).2.2.1)
  obtain ⟨w,hw,hw'⟩ := ((P.dense _ hd).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds _ hr))).exists
  have hwD : w ∈ away D P.d := ⟨hw',hw.2⟩
  obtain ⟨q,hq,he,_⟩ := hD.number isPreconnected_ball ⟨w,hwD⟩
  let Q : Piece n := ⟨P.dim,q,P.Z ∩ A,P.π,D,P.d,hD,hq,he⟩
  refine ⟨Q,⟨⟨hx,ha⟩,mem_ball_self hr,?_⟩,?_,
    (ho.eventually_mem ha).mono fun _ h => (and_iff_left h).symm⟩
  · intro t ht'
    let j : P.fiber (P.π x) := ⟨t,ht'.1.1,ht'.2⟩
    exact congrArg Subtype.val (S.unique j a t (S.mem j) ht'.1.2)
  change q < P.q
  rw [← he _ hwD,← P.degree _ hw]
  apply Set.ncard_lt_ncard _ (P.data.finite _ hw.1).finite
  have hsub : Points P.π (P.Z ∩ A) w ⊆ P.fiber w := fun _ h => ⟨h.1.1,h.2⟩
  apply (Set.ssubset_iff_of_subset hsub).mpr
  obtain ⟨t,ht',hm'⟩ := (hi hw').2.2.2
  exact ⟨t,ht',fun h => interior_subset hm' h.1.2⟩

end Piece

end ANNS.ChapterIII.DiskExtension

