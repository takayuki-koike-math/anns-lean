module

public import ANNS.ChapterIII.WeierstrassTrackedCore

/-! # Stacks over compact projections without open-domain subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E F X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] {n : ℕ} {V : Set E}

theorem Tracked.image {e : X → F} {T : Triangulation X ι} (h : Tracked T e) (he : IsEmbedding e) :
    Tracked (along he.toHomeomorph.symm T) (Subtype.val : range e → F) := by
  intro D G _ _ _ _ _ d p hp hd i
  have he' (x : range e) : e (he.toHomeomorph.symm x) = x.val :=
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply x)
  exact h D G d (he.toHomeomorph.symm ∘ p) (he.toHomeomorph.symm.continuous.comp hp)
    (by rwa [show e ∘ (he.toHomeomorph.symm ∘ p) = Subtype.val ∘ p from funext fun x => he' (p x)]) i

theorem tracked_stack {T : Triangulation V ι} (ht : Tracked T (Subtype.val : V → E))
    {g : Fin n → V → ℝ} (hg : ∀ i, Continuous (g i)) (hr : Tracks Subtype.val g)
    (mg : ∀ x, Monotone (fun i => g i x)) (he : ∀ i j, OnFaces T {x | g i x = g j x})
    {K : Set (E × ℝ)} (hk : IsCompact K) (hKV : Prod.fst '' K ⊆ V) :
    ∃ A : Set (E × ℝ), K ⊆ A ∧ ∃ h : ∀ p : A, p.val.1 ∈ V,
      ∃ κ : Type, ∃ R : Triangulation A κ, Tracked R Subtype.val ∧
        ∀ {p q : A}, Shared R p q →
          let u : V := ⟨p.val.1,h p⟩
          let v : V := ⟨q.val.1,h q⟩
          Shared T u v ∧ ∀ i, p.val.2 = g i u → q.val.2 = g i v := by
  obtain ⟨U,G,hU,hu,hG,heq⟩ := tracked_interpolate ht mg he
  let _ := isCompact_iff_compactSpace.mp (hk.image continuous_fst)
  obtain ⟨s,hs⟩ := core_of_image U (IsEmbedding.inclusion hKV).continuous
  obtain ⟨κ,P,htr,hp⟩ := tracked_core_stack hU s hg hr mg G hG heq
  let e (p : ↥(core U s) × ℝ) := (p.1.val.val,p.2)
  have he' : IsEmbedding e :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap (Homeomorph.refl ℝ).isEmbedding
  let l := he'.toHomeomorph.symm
  have eq (x : range e) : e (l x) = x.val :=
    congrArg Subtype.val (he'.toHomeomorph.apply_symm_apply x)
  have hx (x : range e) : x.val.1 ∈ V := by
    rw [← eq x]
    exact (l x).1.val.property
  refine ⟨range e,?_,hx,κ,along l P,htr.image he',?_⟩
  · intro x h
    exact ⟨(⟨_,hs ⟨x.1,⟨x,h,rfl⟩⟩⟩,x.2),rfl⟩
  intro p q hpq
  obtain ⟨h1,h2⟩ := hp (p := l p) (q := l q) hpq
  have hfst (x : range e) : (l x).1.val = (⟨x.val.1,hx x⟩ : V) :=
    Subtype.ext (congrArg Prod.fst (eq x))
  have hsnd (x : range e) : (l x).2 = x.val.2 := congrArg Prod.snd (eq x)
  rw [hfst p,hfst q] at h1
  simp only [hfst,hsnd] at h2
  exact ⟨hu h1,h2⟩

/-- Only a containing subspace is needed for the next induction step. -/
def Build (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ R : E → E → Prop, (∀ x ∈ K, Rule x R) →
    ∃ D : Set E, K ⊆ D ∧ ∃ ι : Type, ∃ T : Triangulation D ι, Tracked T Subtype.val ∧
      ∀ {x y : D}, Shared T x y → R x.val y.val

end ANNS.ChapterIII.Triangulations.WeierstrassLift
