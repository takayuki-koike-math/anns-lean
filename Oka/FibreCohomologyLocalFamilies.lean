module

public import Oka.FibreCohomologyBundleStrata
public import Oka.GenericCohomologyLocalFamilies

/-! Locally finite families of coefficient maps in all degrees, including simultaneous control of the direct image arrows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
variable {ι α : Type} {H : Y → α}
variable {M₁ M₂ : ι → SheafOfModules.{0} X.R}

variable (v : ∀ c, M₁ c ⟶ M₂ c)
variable (h : ∀ c, ProperSupport f.base (M₁ c)) (m : ∀ c, Coherent X.R (M₁ c))
variable (l : ∀ c, ProperSupport f.base (M₂ c)) (n : ∀ c, Coherent X.R (M₂ c))
variable (u₁ : LocallyFinite (fun c => projected f (M₁ c)))
variable (u₂ : LocallyFinite (fun c => projected f (M₂ c)))

include h m l n u₂ in
theorem family_cokernels : Stratified Y (fun y c => cokernels f (v c) y) := by
  refine Stratified.locally_finite (J := fun c => cokernels f (v c))
    (fun c => cokernels_stratified (v c) (h c) (m c) (l c) (n c)) u₂ ?_
  intro c x y a b
  funext q
  have t := (balance (v c) (l c) (n c) x q).trans (Generic.zero_off (l c) (n c) a q)
  have w := (balance (v c) (l c) (n c) y q).trans (Generic.zero_off (l c) (n c) b q)
  omega

include h m l n u₁ u₂

theorem general_family :
    General Y (fun _ i z => ∀ c, AdaptedAt f (v c) i z) := by
  have g := ((general_locally_finite h m u₁).and (general_locally_finite l n u₂)).and
    (general_constant (family_cokernels v h m l n u₂))
  exact g.mono fun _ _ _ t c => ⟨t.1.1 c,t.1.2 c,t.2.mono fun _ e => congrFun e c⟩

theorem family_strata (r : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧
          AnalyticDimension.PureDim (A i).space.A univ (P.pieceDim i) ∧
          ∀ c, Adapted f (v c) (A i).map := by
  obtain ⟨P,A,b,t,k,w⟩ := (general_family v h m l n u₁ u₂).pieces r
  exact ⟨P,A,b,t,fun i => ⟨k i,(A i).connected_space (P.piece_connected i),b.pure (A i),
    fun c => along (v c) (h c) (m c) (l c) (n c)
      (OpenPart.inclusion (A i).domain) (fun z => w i _ z.property c)⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
