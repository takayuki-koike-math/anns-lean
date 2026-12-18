module

public import Oka.SquareTraceSections

/-! Zero-degree comparison by evaluating on neighbourhood representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

omit [T2Space X] [T2Space X'] in
theorem fibre_zero (hu : k p ∈ U) (x : Sec (push σ M) U) :
    fibre sq v p 0 ((CohomologyPull.sections (trace f (k p) M)).symm
        (ProperBase.restrict σ (k p) M hu x)) =
      (CohomologyPull.sections (trace g p N)).symm
        (ProperBase.restrict τ p N (show p ∈ pre k U from hu) (sectionMap sq v U x)) := by
  apply (CohomologyPull.sections (trace g p N)).injective
  unfold fibre
  rw [AbOver.onSections_formula,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,sections]

theorem at_zero (x : source σ c (k p) M 0) :
    SupportTrace.equiv τ c' p N hg 0 (onStalk sq v d d' c c' p 0 x) =
      fibre sq v p 0 (SupportTrace.equiv σ c (k p) M hf 0 x) := by
  obtain ⟨y,rfl⟩ := (StalkModule.ofIso c (k p) (Grauert.zeroth σ M)).symm.surjective x
  obtain ⟨U,_,hu,s,rfl⟩ := repr y (show k p ∈ (⊤ : Opens Y) from trivial)
  change SupportTrace.equiv τ c' p N hg 0 (onStalk sq v d d' c c' p 0
    (morph c (k p) (Grauert.zeroth σ M).inv (germ c _ hu s))) =
    fibre sq v p 0 (SupportTrace.equiv σ c (k p) M hf 0
      (morph c (k p) (Grauert.zeroth σ M).inv (germ c _ hu s)))
  rw [zero_section,SupportTrace.germ_formula,SupportTrace.germ_formula]
  exact (fibre_zero sq v p hu s).symm
end Oka.Grauert.BaseSquare
