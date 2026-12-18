module

public import Oka.FibreCohomologyBundleStrata
public import Oka.BundleMapChangeImage
public import Oka.FibreCohomologyPasting

/-! Comparison on any further analytic base, expressed using the single composite pullback of coefficients. -/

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
variable {d : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}

variable (s : IsPullback j g f k) (sq : IsPullback d b g i)

def further (s : IsPullback j g f k) (sq : IsPullback d b g i)
    (h : ProperSupport f.base M) (m : Coherent X.R M) (t : ∀ z, Generic.OnBase f M k z) (q : ℕ) :
    (pull i).obj ((image g q).obj ((pull j).obj M)) ≅
      (image b q).obj ((pull (d ≫ j)).obj M) :=
  let _ := Generic.base_change (proper_module s h) (coherent_pull j m) sq
    (fun _ => Generic.OnBase.square h m t s _) q
  asIso (BaseChange.change sq q ((pull j).obj M)) ≪≫ (image b q).mapIso (pullCompose j d M).symm

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
variable (a : Adapted f u k)

theorem further_natural (u : M ⟶ N) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N)
    (r : ∀ z, Generic.OnBase f M k z) (t : ∀ z, Generic.OnBase f N k z) (q : ℕ) :
    (pull i).map ((image g q).map ((pull j).map u)) ≫ (further s sq l n t q).hom =
      (further s sq h m r q).hom ≫ (image b q).map ((pull (d ≫ j)).map u) := by
  simp only [further,Iso.trans_hom,asIso_hom,Functor.mapIso_hom,Iso.symm_hom]
  rw [← Category.assoc,BaseChange.natural,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp]
  congr 2
  rw [← cancel_mono (pullCompose j d N).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,pullCompose_natural,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

def Adapted.change (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N)
    (a : Adapted f u k) (s : IsPullback j g f k) (sq : IsPullback d b g i) (q : ℕ) :
    Change i ((image g q).map ((pull j).map u)) ((image b q).map ((pull (d ≫ j)).map u)) :=
  ⟨further s sq h m a.source q,further s sq l n a.target q,
    further_natural s sq u h m l n a.source a.target q⟩

include h m l n a s sq in
theorem Adapted.further_rank (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) :
    BundleMap.ConstantRank (Y := D) ((image b q).map ((pull (d ≫ j)).map u)) :=
  (a.change h m l n s sq q).constant (a.constant_rank h m l n s t q)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
