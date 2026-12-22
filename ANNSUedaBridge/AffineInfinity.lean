module

public import ANNSUedaBridge.AffineRigidity

/-! # ANNS V.4.10. Local hypotheses in the compactification and smaller neighborhoods. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

/-- A local upper little-o estimate in any one affine chart around each
point at infinity. The chart and threshold may vary with the base point.
No choice of harmonic origins enters this condition. -/
def BelowFirst (D : Bundle A B J) (u : Y → WithBot ℝ) : Prop :=
  ∀ x : X, ∃ i, x ∈ D.U i ∧ ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 x, ∃ R : ℝ,
    ∀ y, D.π y ∈ W → R ≤ ‖D.w i y‖ → u y ≤ ↑(ε * ‖D.w i y‖)

variable {D : Bundle A B J} {u : Y → WithBot ℝ}

theorem BelowFirst.sublinear [CompactSpace X] (h : BelowFirst D u) (p : Gauge D) :
    Sublinear p.ψ u := by
  intro ε hε
  let P := fun S : Set X => ∃ R : ℝ, ∀ y, D.π y ∈ S → R ≤ p.ψ y → u y ≤ ↑(ε * p.ψ y)
  suffices ha : P univ by
    obtain ⟨R,H⟩ := ha
    exact ⟨R,fun y => H y trivial⟩
  refine isCompact_univ.induction_on (p := P) ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨R,hR⟩
    exact ⟨R,fun y hy => hR y (hst hy)⟩
  · rintro s t ⟨R,hR⟩ ⟨T,hT⟩
    exact ⟨max R T,fun y hy h' => hy.elim
      (fun e => hR y e ((le_max_left _ _).trans h'))
      (fun e => hT y e ((le_max_right _ _).trans h'))⟩
  intro x _
  obtain ⟨i,hi,hh⟩ := h x
  obtain ⟨W,hW,R,hR⟩ := hh (ε/2) (half_pos hε)
  let C := ‖p.h i x‖ + 1
  have hb := (p.prim.1 i x hi).continuousAt.norm.eventually
    (Iio_mem_nhds (show ‖p.h i x‖ < C from lt_add_one _))
  refine ⟨W ∩ ((D.U i : Set X) ∩ {t | ‖p.h i t‖ < C}),mem_nhdsWithin_of_mem_nhds
    (inter_mem hW (inter_mem ((D.U i).isOpen.mem_nhds hi) hb)),max (R+C) C,?_⟩
  rintro y ⟨hw,hu,hc⟩ ht
  have hl : ‖p.h i (D.π y)‖ < C := hc
  obtain ⟨a,b⟩ := abs_le.mp ((p.distance hu).trans hl.le)
  obtain ⟨m,k⟩ := max_le_iff.mp ht
  refine (hR y hw (by linarith)).trans (WithBot.coe_le_coe.mpr ?_)
  have e := mul_le_mul_of_nonneg_left (show ‖D.w i y‖ ≤ 2*p.ψ y by linarith) hε.le
  linarith

/-- ANNS V.4.10(ii). Work in *any* compact Hausdorff compactification,
including the fiberwise projective one. Z is the complement of the affine
locus. Only an upper little-o estimate is required. -/
theorem theorem_4_10_ii [ConnectedSpace X] [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (hn : ¬ D.HasSection)
    {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    {e : Y → C} (he : Topology.IsEmbedding e)
    {V : Set C} (ho : IsOpen V) (hz : (range e)ᶜ ⊆ V)
    (hu : B.PshOn u (e ⁻¹' V)) (hs : BelowFirst D u) :
    ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
      ∃ M : WithBot ℝ, ∀ y, e y ∈ W → u y = M := by
  obtain ⟨p⟩ := D.gauge g hg
  have h : Vᶜ ⊆ range e := compl_subset_comm.mp hz
  have hc : IsCompact (e ⁻¹' Vᶜ) := by
    apply he.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset h]
    exact ho.isClosed_compl.isCompact
  obtain ⟨T,hT,ht,M,hm⟩ := p.infinity hn hc (u := u)
    (by simpa only [preimage_compl,compl_compl] using hu) (hs.sublinear p)
  refine ⟨(e '' T)ᶜ,(hT.image he.continuous).isClosed.isOpen_compl,
    compl_subset_compl.mpr (image_subset_range _ _),?_,M,fun y hy => hm y
      (fun h' => hy (mem_image_of_mem _ h'))⟩
  exact compl_subset_comm.mpr (by
    rw [← image_preimage_eq_of_subset h]
    exact image_mono ht)

end
end ANNS.ChapterV.Affine
