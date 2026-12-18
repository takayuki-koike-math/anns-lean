module

public import Oka.RingedDimensionTheorem
public import Oka.SerreSupport

/-! Cartan–Serre finiteness for compact separated support without countability assumptions on the ambient space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

open Serre

theorem reduced_constants : (a.analytic.thick.map ⊤).comp d = a.analytic.atlas.scalars := by
  ext z
  apply a.analytic.functions.ext
  intro x
  exact (eval_germ a.analytic.thick x.property _).symm.trans
    ((a.analytic.eval_residue _).trans ((a.analytic.residue_scalar x.val z).trans
      (a.analytic.atlas.ev_scalars z x).symm))

variable (h : IsCompact (moduleSupport M))
  (s : (moduleSupport M).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) (t : Coherent R M)
include a h s t

theorem cartan_serre (q : ℕ) :
    let _ := complexModule d M q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf R).obj M).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal X) a.analytic.atlas point
  let u := toPointLift d a.analytic.thick a.analytic.atlas g a.reduced_constants
  have k : SeparatedOnSupport (terminal X) M := fun _ _ hx _ hz e => s hx.1 hz.1 e
  have v := grauert_separated_on_support u a.analytic.atlas point_atlas
    (properSupport_of_compact _ h) k t q
  have l := finite_of_direct u.σ point_atlas.scalars point_atlas.scalars_onto q v.1
  have e : (pull u.σ ⊤).comp point_atlas.scalars = d :=
    toPointRing_scalars d (terminal X) point_atlas
  rw [e] at l
  exact l

theorem compact_vanishing (v : ∀ x, a.moduleDim M x ≤ n) (l : n < q) :
    Subsingleton (((SheafOfModules.toSheaf R).obj M).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal X) a.analytic.atlas point
  let u := toPointLift d a.analytic.thick a.analytic.atlas g a.reduced_constants
  have k : SeparatedOnSupport (terminal X) M := fun _ _ hx _ hz e => s hx.1 hz.1 e
  have r : Bounded a.analytic.functions (moduleSupport M) n := fun x _ =>
    (a.moduleDim_eq t x).symm.le.trans (v x)
  have z := LocalDimension.vanishing u a.analytic.atlas point_atlas (properSupport_of_compact _ h)
    k t (fun _ => r.subset inter_subset_left) l
  have off := Leray.zero_support.mp z
  have w : ZeroOn (((direct u.σ).rightDerived q).obj M) ⊤ :=
    zeroOn_iff.mpr fun _ _ hy => by rw [off] at hy; exact hy.elim
  let e := pointEquiv u.σ point_atlas.scalars M q
  refine ⟨fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  exact congrArg e ((w le_rfl x).trans (w le_rfl y).symm)
end Oka.Grauert.Ringed.IsComplexSpace
