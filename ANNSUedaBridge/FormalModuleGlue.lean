module

public import ANNSUedaBridge.FormalModuleQuotient

/-! # ANNS IV.2.19. Gluing prescribed analytic germs on an arbitrary open subset -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

theorem sec_ext {s t : Coherence.Sec M B}
    (e : ∀ x (b : x ∈ B), atGerm M b s = atGerm M b t) : s = t :=
  TopCat.Presheaf.section_ext (X := R.space.toTopCat)
    ((SheafOfModules.toSheaf.{0} (ComplexGeometry.structureSheaf R)).obj M) B s t e

theorem glue (M : Sh R) (B : Opens R.space)
    (P : ∀ x : R.space, x ∈ B → At M x → Prop)
    (uniq : ∀ x (b : x ∈ B) (u v : At M x), P x b u → P x b v → u = v)
    (loc : ∀ x : B, ∃ (W : Opens R.space) (i : W ≤ B), x.val ∈ W ∧
      ∃ s : Coherence.Sec M W, ∀ y (w : y ∈ W), P y (i w) (atGerm M w s)) :
    ∃ s : Coherence.Sec M B, ∀ x (b : x ∈ B), P x b (atGerm M b s) := by
  choose W i h s t using loc
  have c : B ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,h _⟩
  have d : TopCat.Presheaf.IsCompatible (X := R.space.toTopCat) M.val.presheaf W s := by
    intro x y
    change Coherence.cut M (show W x ⊓ W y ≤ W x from inf_le_left) (s x) =
      Coherence.cut M inf_le_right (s y)
    refine sec_ext (M := M) fun z b => ?_
    rw [atGerm_cut,atGerm_cut]
    exact uniq _ (i x b.1) _ _ (t x z b.1) (t y z b.2)
  obtain ⟨a,e,_⟩ := TopCat.Sheaf.existsUnique_gluing' (X := R.space.toTopCat)
    ((SheafOfModules.toSheaf.{0} (ComplexGeometry.structureSheaf R)).obj M)
    W B (fun x => homOfLE (i x)) c _ d
  refine ⟨a,?_⟩
  intro x b
  let q : B := ⟨x,b⟩
  have w := t q x (h q)
  rw [← show Coherence.cut M (i q) a = s q from e q,atGerm_cut] at w
  exact w

theorem off_part (J : DefiningIdeal R) (M : Sh R) (n : ℕ) (a : x ∉ J.support) :
    part (J.atPoint x) (At M x) n = ⊤ := by
  simp only [part,J.off_support a,← Ideal.one_eq_top,one_pow,one_smul]

theorem off_zero (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) (a : x ∉ J.support) (z : At (Powers.quotient J M n) x) : z = 0 := by
  obtain ⟨w,rfl⟩ := at_surjective (Powers.proj J M n) x z
  rw [Powers.proj_zero h hj hm,off_part J M n a]
  exact Submodule.mem_top

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
