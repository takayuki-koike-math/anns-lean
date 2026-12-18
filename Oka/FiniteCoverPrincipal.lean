module

public import Oka.FiniteCoverScalar

/-! Exactness for a cut by one parameter on every term of the complex at the centre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (p : Y) (d : ℂ →+* Coeff R ⊤) {z : Coeff S ⊤}
variable [T2Space Y] [LocallyCompactSpace Y]

theorem GoodCover.principal (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (h : ∀ x, f x = p → Function.Injective (scale T d M x (pull u.σ ⊤ z))) (n : ℕ) :
    ShortLinear (push u c Ω l p (times T M (pull u.σ ⊤ z)) n)
      (push u c Ω l p (proj u M z) n) := by
  let s := pull u.σ ⊤ z
  have e := r.short u c p b (Principal.exact_sequence T M s) (Principal.coherent T M s hM) n
  have k := r.factor u c p b d hf hM h n
  have eq (v : G c (term u Ω l M n) p) :
      push u c Ω l p (Principal.inc T M s) n (push u c Ω l p (Principal.onto T M s) n v) =
        push u c Ω l p (times T M s) n v := by
    rw [push_comp,Principal.onto_inc]
  refine ⟨fun x y t => k.1 (e.inj ((eq x).trans (t.trans (eq y).symm))),?_,e.onto⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := (e.exact x).mp hx
    obtain ⟨v,rfl⟩ := k.2 w
    exact ⟨v,(eq v).symm.trans hw⟩
  · rintro ⟨v,rfl⟩
    exact (e.exact _).mpr ⟨_,eq v⟩

theorem GoodCover.reduction (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (h : ∀ x, f x = p → Function.Injective (scale T d M x (pull u.σ ⊤ z)))
    (P : Ideal (stalk S p)) (a : ∀ v, StalkRing.global S p z * v ∈ P → v ∈ P) :
    let _ := StalkRing.ring D p
    Perfect.Reduction P (StalkRing.global S p z) (cochainMap u c Ω l p (proj u M z)) := by
  let _ := StalkRing.ring D p
  have e := r.principal u c p d b hf hM h
  refine ⟨a,?_,fun n => (e n).onto,?_⟩
  · intro n x y t
    apply (e n).inj
    rw [scalar_push,scalar_push]
    exact t
  · intro n x
    refine ((e n).exact x).trans (exists_congr fun y => ?_)
    rw [scalar_push]
    exact eq_comm
end Oka.Grauert.Perfect
