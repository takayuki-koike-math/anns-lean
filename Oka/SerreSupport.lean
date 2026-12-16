module

public import Oka.SerreThickening
public import Oka.GrauertProperSupport

/-! Cartan–Serre on a possibly noncompact complex space for modules with compact support. A uniform upper vanishing bound for any fixed compact support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {N : SheafOfModules.{0} R}



theorem cartan_serre_support_thickening (T : Thickening R A) (a : Atlas A)
    (c : ℂ →+* Coeff R ⊤) (hc : (T.map ⊤).comp c = a.scalars)
    (hk : IsCompact (moduleSupport N)) (hN : Coherent R N) (q : ℕ) :
    let _ := complexModule c N q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf R).obj N).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal X) a point
  let u := toPointLift c T a g hc
  have h := grauert_on_support u a point_atlas (properSupport_of_compact _ hk) hN q
  have hh := finite_of_direct u.σ point_atlas.scalars point_atlas.scalars_onto q h.1
  have e : (pull u.σ ⊤).comp point_atlas.scalars = c :=
    toPointRing_scalars c (terminal X) point_atlas
  rw [e] at hh
  exact hh

theorem cartan_serre_support (a : Atlas A) (hk : IsCompact (moduleSupport M))
    (hM : Coherent A.R M) (q : ℕ) :
    let _ := complexModule a.scalars M q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj M).H q) :=
  cartan_serre_support_thickening A.trivialThickening a a.scalars (by ext; rfl) hk hM q

open Resolution

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem vanishing_of_exact (J : InjectiveResolution N) (n : ℕ) (h : ExactOn J ⊤ n) :
    Subsingleton ((under N).H (n+1)) := by
  obtain ⟨φ,hs,hz,_⟩ := compute J (n+1)
  have e (x : (under N).H (n+1)) : x = 0 := by
    obtain ⟨y,rfl⟩ := hs x
    apply (hz y).mpr
    obtain ⟨u,hu⟩ := h (action (inc J _) ⊤ y) (action_null (inc_d J _) y)
    refine ⟨u,Cech.inj (inc_mono J _) _ ?_⟩
    rw [action_comp,proj_inc,hu]
  exact ⟨fun x y => (e x).trans (e y).symm⟩

/-- Only compactness of the closed support matters. The bound works
simultaneously for every coherent sheaf supported on a smaller set. -/
theorem cohomology_bound (T : Thickening R A) (a : Atlas A)
    (hk : IsCompact (moduleSupport N)) :
    ∃ m : ℕ, ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ moduleSupport N →
      Coherent R L → ∀ q ≥ m, Subsingleton (((SheafOfModules.toSheaf R).obj L).H q) := by
  let p : Pt := ⟨0,trivial⟩
  have h := properSupport_of_compact (terminal X) hk
  obtain ⟨C,hc⟩ := h.cover a p
  refine ⟨max 1 C.s.card,?_⟩
  intro L hl hL q hq
  cases q with
  | zero => omega
  | succ n =>
    have he : Carries L ⊤ (C.s.sup C.small) :=
      fun x _ hx => hc x (show terminal X x ∈ C.base from C.mem) (hl hx)
    apply vanishing_of_exact (injectiveResolution L)
    apply he.restrict.exact _ inf_le_left
    refine exact_cover _ C.small C.s ?_ (by omega)
    intro t _ ht
    rw [top_inf_eq]
    exact Layers.acyclic (T := T) hL (C.intersect_compact t ht)
      subset_closure (finite_stein _ C.smallStein t ht)

end Oka.Grauert
