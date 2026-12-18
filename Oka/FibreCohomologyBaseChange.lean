module

public import Oka.FibreCohomologyBasePoint
public import Oka.FibreCohomologyFunctor

/-! Natural change of the actual fibre cohomology functor. Isomorphisms on coherent objects with proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 167000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {d : T ⟶ W} {c : T ⟶ X} {p : T ⟶ Z} {l : Z ⟶ Y}

def rebase (s : IsPullback j g f k) (q : ℕ) (z : Z) (M : SheafOfModules.{0} X.R) :
    ↥(group f M q (k.base z)) →ₗ[ℂ] ↥(group g ((pull j).obj M) q z) :=
  transport star ((changePoint s q z).app M)
    (toGerm f M q (k.base z)) (toGerm g ((pull j).obj M) q z).symm

theorem rebase_germ (s : IsPullback j g f k) (q : ℕ) (z : Z) (M : SheafOfModules.{0} X.R)
    (x : ↥(group f M q (k.base z))) :
    toGerm g ((pull j).obj M) q z (rebase s q z M x) =
      morph pt.scalars star ((changePoint s q z).app M) (toGerm f M q (k.base z) x) :=
  (toGerm g ((pull j).obj M) q z).apply_symm_apply _

theorem rebase_natural (s : IsPullback j g f k) (q : ℕ) (z : Z) (u : M ⟶ N)
    (x : ↥(group f M q (k.base z))) :
    rebase s q z N (atFibre f u q (k.base z) x) =
      atFibre g ((pull j).map u) q z (rebase s q z M x) := by
  apply (toGerm g ((pull j).obj N) q z).injective
  rw [rebase_germ,on_germs,on_germs,rebase_germ,← ComplexStalk.comp,← ComplexStalk.comp,
    changePoint_natural]

theorem rebase_bijective (s : IsPullback j g f k) (q : ℕ) (z : Z)
    (h : ProperSupport f.base M) (m : Coherent X.R M) :
    Function.Bijective (rebase s q z M) :=
  (transport_bijective star ((changePoint s q z).app M)
    (toGerm f M q (k.base z)) (toGerm g ((pull j).obj M) q z).symm).mpr
    (changePoint_iso s q z h m)

def changeFibre (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    functor f q (k.base z) ⟶ pull j ⋙ functor g q z where
  app M := ModuleCat.ofHom (X := ↥(group f M q (k.base z)))
    (Y := ↥(group g ((pull j).obj M) q z)) (rebase s q z M)
  naturality M N u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact rebase_natural s q z u

theorem changeFibre_iso (s : IsPullback j g f k) (q : ℕ) (z : Z)
    (h : ProperSupport f.base M) (m : Coherent X.R M) :
    IsIso ((changeFibre s q z).app M) := by
  have w := rebase_bijective s q z h m
  have : Mono ((changeFibre s q z).app M) :=
    (ModuleCat.mono_iff_injective _).mpr w.1
  have : Epi ((changeFibre s q z).app M) :=
    (ModuleCat.epi_iff_surjective _).mpr w.2
  exact isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
