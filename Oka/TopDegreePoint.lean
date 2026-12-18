module

public import Oka.TopDegreeTests

/-! Top base change along any analytic test based at one point, with only a bound on that single original fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open BaseChange AnalyticDimension

theorem around (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    ∃ (U : Opens Y) (d : ℕ), y ∈ U ∧ IsStein (OpenPart.space U).A ∧
      Bounded (OpenPart.space U).A univ d ∧
      ∀ z ∈ U, Bounded X.A (moduleSupport M ∩ Fiber f.base z) q := by
  have e := FibreDimension.not_jumpOn f (support_analytic_thickening X.T X.atlas m)
  let P : Opens Y := ⟨(FibreDimension.jumpOn f (moduleSupport M) (q+1))ᶜ,
    (FibreDimension.support_analytic h m _).closed.isOpen_compl⟩
  obtain ⟨U,d,u,l,v,r⟩ := neighborhood y (P := P) ((e y q).mpr b)
  exact ⟨U,d,u,v,r,fun z hz => (e z q).mp (l hz)⟩

theorem point_test (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) [Subsingleton Z]
    (k : Z ⟶ Y) (r : ∀ z, k.base z = y) : IsIso (comparison f k q M) := by
  obtain ⟨U,d,u,H,D,e⟩ := around h m y b
  have l (z : Z) : k.base z ∈ U := by rwa [r]
  let i := OpenPart.lift U k l
  let t := OpenPart.inclusion (X := Y) U
  let s := FibreProduct.canonical f t
  let a := FibreProduct.canonical (pullback.snd f t) i
  have B : Bound (pullback.snd f t) ((pull (pullback.fst f t)).obj M) q :=
    fun z => on_pullback s m z (e _ z.property)
  have n := coherent_pull (pullback.fst f t) m
  have p := proper_module s h
  have x := test (B.upper p n) n H D a
  have w := flat_change s h m (open_flat (OpenPart.immersion _)) q
  have o : IsIso (change (a.paste_horiz s) q M) := by
    apply (horizontal_iso s a q M).mpr
    unfold changeOf
    infer_instance
  have v := (canonical_tests (a.paste_horiz s) q h m).2.2.mp o
  have t' : i ≫ t = k := OpenPart.lift_comp _ _ _
  rw [t'] at v
  exact v
end Oka.Grauert.AnalyticSpace.TopDegree
