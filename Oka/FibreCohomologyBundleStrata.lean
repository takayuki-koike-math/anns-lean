module

public import Oka.FibreCohomologyBundleLocus

/-! Simultaneous connected smooth strata for any finite family of coefficient morphisms in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
variable {ι α : Type} [Finite ι] {H : Y → α}
variable {M₁ M₂ : ι → SheafOfModules.{0} X.R}

theorem morphism_strata (v : ∀ c, M₁ c ⟶ M₂ c)
    (h : ∀ c, ProperSupport f.base (M₁ c)) (m : ∀ c, Coherent X.R (M₁ c))
    (l : ∀ c, ProperSupport f.base (M₂ c)) (n : ∀ c, Coherent X.R (M₂ c))
    (r : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧
          AnalyticDimension.PureDim (A i).space.A univ (P.pieceDim i) ∧
          ∀ c, Adapted f (v c) (A i).map := by
  have G := General.all (X := Y) (G := fun c _ k z => AdaptedAt f (v c) k z)
    (fun c => general (v c) (h c) (m c) (l c) (n c))
  obtain ⟨P,A,b,t,k,w⟩ := G.pieces r
  exact ⟨P,A,b,t,fun i => ⟨k i,(A i).connected_space (P.piece_connected i),b.pure (A i),
    fun c => along (v c) (h c) (m c) (l c) (n c)
      (OpenPart.inclusion (A i).domain) (fun z => w i _ z.property c)⟩⟩

theorem strata (u : M ⟶ N) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted (images f u) ∧
        ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧ Adapted f u (A i).map := by
  obtain ⟨P,A,b,t,k,w⟩ := (general u h m l n).pieces (images_stratified u h m l n)
  exact ⟨P,A,b,t,fun i => ⟨k i,(A i).connected_space (P.piece_connected i),
    along u h m l n (OpenPart.inclusion (A i).domain) (fun z => w i _ z.property)⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
