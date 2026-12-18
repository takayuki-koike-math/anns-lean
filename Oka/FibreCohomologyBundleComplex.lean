module

public import Oka.AnalyticSpaceProjectionAdditive
public import Oka.FibreCohomologyBundleStrata
public import Oka.FibreCohomologyHomology
public import Oka.BundleMapHomologyRank

/-! Common regular pieces for both differentials of a three-term coefficient complex. -/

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
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {S : ShortComplex (SheafOfModules.{0} X.R)}

structure AdaptedComplex (f : X ⟶ Y) (S : ShortComplex (SheafOfModules.{0} X.R))
    (k : Z ⟶ Y) : Prop where
  left : Adapted f S.f k
  right : Adapted f S.g k

abbrev directComplex (j : W ⟶ X) (g : W ⟶ Z)
    (S : ShortComplex (SheafOfModules.{0} X.R)) (q : ℕ) :=
  (S.map (pull j)).map (image g q)

variable (S : ShortComplex (SheafOfModules.{0} X.R))
variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
include h m l n p c

theorem complex_strata :
    ∃ (P : AnalyticFiltration Y) (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted (homologyDimension f S) ∧
        ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧
          AnalyticDimension.PureDim (A i).space.A univ (P.pieceDim i) ∧
          AdaptedComplex f S (A i).map := by
  obtain ⟨P,A,b,t,k,w⟩ :=
    ((general S.f h m l n).and (general S.g l n p c)).pieces (homology_stratified S h m l n p c)
  exact ⟨P,A,b,t,fun i => ⟨k i,(A i).connected_space (P.piece_connected i),b.pure (A i),
    ⟨along S.f h m l n (OpenPart.inclusion (A i).domain) (fun z => (w i _ z.property).1),
     along S.g l n p c (OpenPart.inclusion (A i).domain) (fun z => (w i _ z.property).2)⟩⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
