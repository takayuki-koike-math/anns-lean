module

public import Oka.FlatCutScalar

/-! The quotient sheaf induces the quotient by the ideal of germs on every cochain stalk. -/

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
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (p) (r : GoodCover R B f Ω l) (b : Atlas B)
variable (hM : Coherent R M) {s : List (Coeff S ⊤)}
include r b hM

theorem GoodCover.out_kernel (s : List (Coeff S ⊤)) (j : ℕ)
    (x : G c (term u Ω l M j) p) :
    push u c Ω l p (Adic.out u M s) j x = 0 ↔ x ∈ multiples D c p (term u Ω l M j) s := by
  induction s generalizing M with
  | nil =>
    rw [multiples,Submodule.mem_bot]
    exact iff_of_eq (congrArg (· = 0) (push_identity u Ω l p c j x))
  | cons z s ih =>
    have h := r.scaled u p c b hM z j
    rw [Adic.out_cons,← push_comp]
    refine (ih (fibre_coherent u M z hM) (push u c Ω l p (proj u M z) j x)).trans ?_
    rw [Adic.mem_cons]
    constructor
    · intro t
      obtain ⟨v,hv,e⟩ := r.lift_multiples u p c b hM z j t
      obtain ⟨a,ha⟩ := (h (x-v)).mp (by rw [map_sub,e,sub_self])
      exact ⟨a,v,hv,by rw [ha,sub_add_cancel]⟩
    · rintro ⟨a,v,hv,rfl⟩
      rw [map_add,(h _).mpr ⟨a,rfl⟩,zero_add]
      exact Adic.morph_mem D c p _ hv

theorem GoodCover.modulo (s : List (Coeff S ⊤)) :
    let _ := StalkRing.ring D p
    Modulo (germIdeal p s) (cochainMap u c Ω l p (Adic.out u M s)) := by
  let _ := StalkRing.ring D p
  refine ⟨fun j => r.epi u p c b _ hM (Adic.coherent T M hM _) j,?_⟩
  intro j x
  exact (r.out_kernel u p c b hM s j x).trans
    (StalkModule.mem_germIdeal c (term u Ω l M j) p D s x).symm
end Oka.Grauert.Perfect
