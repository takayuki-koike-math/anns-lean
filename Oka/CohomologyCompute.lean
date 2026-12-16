module

public import Oka.CohomologyShift

/-! The comparison on global syzygy sections, including degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}

open Resolution
variable (J : InjectiveResolution M)



abbrev hzero (M : SheafOfModules.{0} R) : Sec M ⊤ ≃+ (under M).H 0 :=
  (Sheaf.H.equiv₀ (under M) (isTerminalTop (α := Opens X))).symm

theorem hzero_smul (s : Coeff R ⊤) (x : Sec M ⊤) :
    hzero M (s • x) = Sheaf.H.map (mult M s) 0 (hzero M x) := by
  refine Eq.trans ?_ (Sheaf.H.equiv₀_symm_naturality
    (isTerminalTop (α := Opens X)) (mult M s) x).symm
  change hzero M (s • x) = hzero M (ρ R (le_refl (⊤ : Opens X)) s • x)
  rw [Transfer.ρ_id]

theorem delta_zero (j : ℕ) (x : Sec (syz J (j+1)) ⊤) :
    δ J j 0 (hzero _ x) = 0 ↔ Cech.Boundary J (j+1) x := by
  constructor
  · exact fun hx => Sheaf.H.longSequence_equiv₀_exact₃ (under_exact (row_exact J j))
      (isTerminalTop (α := Opens X)) x hx
  · rintro ⟨y,rfl⟩
    let S := (row J j).map (SheafOfModules.toSheaf R)
    have he : hzero _ (action (proj J j) ⊤ y) =
        Sheaf.H.map S.g 0 (hzero (term J j) y) :=
      (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) S.g y).symm
    rw [he]
    exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
      ((Sheaf.H.longSequence_exact (under_exact (row_exact J j)) 0 1 rfl).zero 1))
      (hzero (term J j) y)

theorem compute (q : ℕ) :
    ∃ φ : Sec (syz J q) ⊤ →+ (under M).H q, Function.Surjective φ ∧
      (∀ x, φ x = 0 ↔ Cech.Boundary J q x) ∧
      ∀ (s : Coeff R ⊤) x, φ (s • x) = Sheaf.H.map (mult M s) q (φ x) := by
  cases q with
  | zero =>
    refine ⟨(hzero M).toAddMonoidHom,(hzero M).surjective,?_,fun s x => hzero_smul s x⟩
    exact fun x => (hzero M).map_eq_zero_iff
  | succ j =>
    obtain ⟨e,he⟩ := shift J j 0 (j+1) (by omega)
    let u := hzero (syz J (j+1))
    refine ⟨e.toAddMonoidHom.comp ((δ J j 0).comp u.toAddMonoidHom),
      e.surjective.comp ((delta_onto J j 0).comp u.surjective),?_,?_⟩
    · intro x
      change e (δ J j 0 (hzero _ x)) = 0 ↔ _
      rw [e.map_eq_zero_iff,delta_zero]
    · intro a x
      change e (δ J j 0 (hzero _ (a • x))) = _
      rw [hzero_smul]
      exact (congrArg e (delta_smul a (row_exact J j) 0 (u x))).trans
        (he a (δ J j 0 (u x)))

end Oka.Grauert.Serre
