module

public import Oka.CurveDomains

/-! For finite maps of smooth curve charts the structure sheaf is regular over every base point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (d : Coordinate A) (c : Coordinate B) (g : Map A B f)


include d in
theorem avoid_finite {E : Set X} (he : E.Finite) {U : Opens X} {x : X} (hx : x ∈ U) :
    ∃ y ∈ U, y ∉ E := by
  let _ := d.model.embedding.t2Space
  obtain ⟨P,hP,ho,hp⟩ := mem_nhds_iff.mp (finite_isolated he x)
  obtain ⟨y,hy,hn⟩ := d.other (show x ∈ U ⊓ (⟨P,ho⟩ : Opens X) from ⟨hx,hp⟩)
  exact ⟨y,hy.1,fun e => hn (hP hy.2 e)⟩

include d in
theorem cancel_finite (z : Coeff A.R ⊤) (hz : {x | A.val z x = 0}.Finite)
    {U : Opens X} (s : Coeff A.R U) (h : ρ A.R le_top z * s = 0) : s = 0 := by
  apply A.ext
  intro x
  rw [map_zero]
  by_contra hn
  obtain ⟨V,i,hv,hV⟩ := near_nonzero x.property hn
  obtain ⟨y,hy,he⟩ := avoid_finite d hz hv
  have e := congrArg (A.ev ⟨y,i hy⟩) h
  rw [map_mul,A.res,map_zero] at e
  exact hV ⟨y,hy⟩ ((mul_eq_zero.mp e).resolve_left he)

include d in
theorem finite_regular (h : FiniteOver f) (p : Y) :
    Regular (liftReduced g) (SheafOfModules.unit A.R) (c.parameter p) := by
  let z : Coeff A.R ⊤ := pull g.ringMap ⊤ (c.parameter p)
  have hz : {x | A.val z x = 0}.Finite := by
    apply (h.finite p).subset
    intro x hx
    have e : A.val z x = B.val (c.parameter p) (f x) := g.ev (V := ⊤) (c.parameter p) ⟨x,trivial⟩
    exact c.only p (f x) (e.symm.trans hx)
  apply (SheafOfModules.forget A.R).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  change Function.Injective (fun x : Coeff A.R U.unop => ρ A.R le_top z * x)
  intro x y he
  dsimp only at he
  exact sub_eq_zero.mp (cancel_finite d z hz _ (by rw [mul_sub,he,sub_self]))

end Oka.Grauert.Curve
