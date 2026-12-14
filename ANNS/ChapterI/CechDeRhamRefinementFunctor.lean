module

public import ANNS.ChapterI.CechDeRhamRefinementComparison

/-! # Functoriality and choice independence of cover refinement

Actual restriction maps compose and preserve identities. On the proved
degree-one comparison range, the induced constant Cech map is independent
of the chosen refinement index map; only the inclusion of open unions
matters. This is a conclusion of naturality, not a compatibility input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham.Refinement
open OpenEuclideanForms OpenFormRestriction

variable {E ι κ ι₃ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {U : ι → Opens E} {V : κ → Opens E} {W : ι₃ → Opens E}

def identity (U : ι → Opens E) : Refinement U U := ⟨id,fun _ ↦ le_rfl⟩

def comp (R : Refinement U V) (S : Refinement V W) : Refinement U W :=
  ⟨R.index ∘ S.index,fun i ↦ (S.subset i).trans (R.subset (S.index i))⟩

theorem forms_identity (p q : ℕ) (a : Cochain (F := F) U p q) :
    (identity U).forms p q a=a := by
  funext t
  exact restriction_self (intersection U t) (a t)

theorem forms_comp (R : Refinement U V) (S : Refinement V W) (p q : ℕ)
    (a : Cochain (F := F) U p q) :
    (R.comp S).forms p q a=S.forms p q (R.forms p q a) := by
  funext t
  exact (restriction_comp (intersection W t) (intersection V (S.index ∘ t))
    (intersection U (R.index ∘ S.index ∘ t)) (S.intersection_le t)
    (R.intersection_le (S.index ∘ t)) (a (R.index ∘ S.index ∘ t))).symm

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem constants_identity (q : ℕ) (a : ConstantCochain (F := F) U q) :
    (identity U).constants q a=a := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem constants_comp (R : Refinement U V) (S : Refinement V W) (q : ℕ)
    (a : ConstantCochain (F := F) U q) :
    (R.comp S).constants q a=S.constants q (R.constants q a) := rfl

theorem globalCohomology_identity (p : ℕ) (q : OpenDeRham.Cohomology (F := F) (ambient U) p) :
    (identity U).globalCohomology p q=q := by
  obtain ⟨a,rfl⟩ := OpenDeRham.classOf_surjective (ambient U) p q
  change OpenDeRham.classOf (ambient U) p ((identity U).globalCycles p a)=
    OpenDeRham.classOf (ambient U) p a
  congr 1
  apply Subtype.ext
  exact restriction_self (ambient U) a.val

theorem globalCohomology_comp (R : Refinement U V) (S : Refinement V W) (p : ℕ)
    (q : OpenDeRham.Cohomology (F := F) (ambient U) p) :
    (R.comp S).globalCohomology p q=S.globalCohomology p (R.globalCohomology p q) := by
  obtain ⟨a,rfl⟩ := OpenDeRham.classOf_surjective (ambient U) p q
  change OpenDeRham.classOf (ambient W) p ((R.comp S).globalCycles p a)=
    OpenDeRham.classOf (ambient W) p (S.globalCycles p (R.globalCycles p a))
  congr 1
  apply Subtype.ext
  exact (restriction_comp _ _ _ S.ambient_le R.ambient_le a.val).symm

theorem constantH1_identity (q : ConstantH1 (F := F) U) : (identity U).constantH1 (F := F) q=q := by
  obtain ⟨a,rfl⟩ := (constantBoundaryOne (F := F) U).range.mkQ_surjective q
  rfl

theorem constantH1_comp (R : Refinement U V) (S : Refinement V W) (q : ConstantH1 (F := F) U) :
    (R.comp S).constantH1 (F := F) q=S.constantH1 (F := F) (R.constantH1 (F := F) q) := by
  obtain ⟨a,rfl⟩ := (constantBoundaryOne (F := F) U).range.mkQ_surjective q
  rfl

theorem globalCohomology_independent (R S : Refinement U V) (p : ℕ) :
    R.globalCohomology (F := F) p=S.globalCohomology (F := F) p := rfl

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem constantH1_independent_goodCover (R S : Refinement U V)
    (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))
    (hV : ∀ t : Fin 2 → κ,IsPreconnected (intersection V t : Set E))
    (hCU : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hCV : ∀ t : Fin 1 → κ,(intersection V t : Set E).Nonempty → ContractibleSpace (intersection V t)) :
    R.constantH1 (F := F)=S.constantH1 (F := F) := by
  apply LinearMap.ext
  intro q
  obtain ⟨a,rfl⟩ := (firstCohomologyGoodCoverEquiv (F := F) U hU hCU).surjective q
  rw [R.firstComparison_natural hU hV hCU hCV,S.firstComparison_natural hU hV hCU hCV]
  rfl

end ANNS.CechDeRham.Refinement
