module

public import Oka.FlatChangeLift
public import Oka.MatrixCutCohomology

/-! A split outgoing differential gives bijective comparison for every finite list of equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

variable (p) (r : GoodCover R B f Ω l) (b : Atlas B) (hM : Coherent R M)
variable (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ)
variable (s : List (Coeff S ⊤)) {J K L : Type}
variable (ht : let _ := StalkRing.ring D p
               TermFlat (terms u c Ω l p M))
include r b hM h hp ht

theorem GoodCover.split_compare :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q ⊥ F G →
      Split G → Function.Bijective (Adic.compare u M q c p s) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c (Parameter.image u M q) p
  dsimp only
  intro F G m t
  obtain ⟨onto,ker⟩ := m.exact (fun z => r.acts u c b hM h hp q z)
    (r.modulo u p c b hM s) ht (r.cut_induces u p c b hM h hp q s) t
  refine ⟨?_,(RegularSequence.onto_iff u M q c p s).mpr onto⟩
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Adic.compare_mk]
  exact fun hx => (Submodule.Quotient.mk_eq_zero _).mpr
    ((StalkModule.mem_germIdeal c (Parameter.image u M q) p D s x).mp (ker _ hx))
end Oka.Grauert.Perfect
