module

public import Oka.DerivedSectionsNaturality
public import Oka.SyzygyComputation

/-! The derived global-sections functor and ordinary sheaf cohomology agree naturally in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DerivedSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Resolution HomologicalComplex InjectiveResolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (U : Opens X)
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N) (q : ℕ)

theorem comparison :
    ∃ e : ((derived R ⊤ q).obj M) ≃+ (under M).H q, ∀ x,
      e (classOf ⊤ I q x) = Canonical.compute I q x :=
  Serre.common_kernel (classOf ⊤ I q).toAddMonoidHom (Canonical.compute I q)
    (class_onto ⊤ I q) (Canonical.compute_onto I q)
    (fun x => (class_zero ⊤ I q x).trans (Canonical.compute_zero I q x).symm)

def compare : ((derived R ⊤ q).obj M) ≃+ (under M).H q := (comparison I q).choose

theorem compare_class (x : Sec (syz I q) ⊤) :
    compare I q (classOf ⊤ I q x) = Canonical.compute I q x :=
  (comparison I q).choose_spec x

theorem natural (x : (derived R ⊤ q).obj M) :
    compare J q ((derived R ⊤ q).map a x) =
      Sheaf.H.map (Canonical.mapAb a) q (compare I q x) := by
  obtain ⟨y,rfl⟩ := class_onto ⊤ I q x
  rw [class_natural,compare_class,compare_class,Canonical.compute_natural]

theorem independent (L : InjectiveResolution M) : compare I q = compare L q := by
  ext x
  have h := natural (𝟙 M) I L q x
  have e : Canonical.mapAb (𝟙 M) = 𝟙 (under M) := (SheafOfModules.toSheaf R).map_id _
  rw [(derived R ⊤ q).map_id,e,Sheaf.H.map_id_apply] at h
  exact h.symm

theorem compare_smul (s : Coeff R ⊤) (x : (derived R ⊤ q).obj M) :
    compare I q (s • x) =
      Sheaf.H.map (Serre.mult M s) q (compare I q x) := by
  obtain ⟨y,rfl⟩ := class_onto ⊤ I q x
  rw [← map_smul,compare_class,compare_class,Canonical.compute_smul]

def equiv (M : SheafOfModules.{0} R) (q : ℕ) :
    ((derived R ⊤ q).obj M) ≃+ (under M).H q :=
  compare (injectiveResolution M) q

theorem vanish_iff (M : SheafOfModules.{0} R) (q : ℕ) :
    Subsingleton ((derived R ⊤ q).obj M) ↔ Subsingleton ((under M).H q) :=
  ⟨fun _h => (equiv M q).surjective.subsingleton,
    fun _h => (equiv M q).injective.subsingleton⟩
end Oka.Grauert.DerivedSections
