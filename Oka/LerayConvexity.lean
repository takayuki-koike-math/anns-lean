module

public import Oka.LerayTestFamilies
public import Oka.ConvexInterpolation
public import Oka.CohomologyReducedAction

/-! A noncompact holomorphic hull yields a closed discrete ideal with infinite-dimensional first cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Remmert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

def FiniteH (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) : Prop :=
  let _ := complexModule c M q
  FiniteDimensional ℂ ((under M).H q)

theorem finiteH_forget (T : Thickening R A) (a : Atlas A)
    (c : ℂ →+* Coeff R ⊤) (hc : (T.map ⊤).comp c = a.scalars)
    (N : SheafOfModules.{0} A.R) (q : ℕ) :
    FiniteH c ((Layers.forget T).obj N) q ↔ FiniteH a.scalars N q := by
  let _ := complexModule c ((Layers.forget T).obj N) q
  let _ := complexModule a.scalars N q
  let e := forgetEquiv T N c a hc q
  unfold FiniteH
  exact ⟨fun _ => Module.Finite.of_surjective e.toLinearMap e.surjective,
    fun _ => Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective⟩

theorem isolated_of (h : IsClosed E) (he : _root_.IsDiscrete E) : Isolated E := by
  intro p
  by_cases hp : p ∈ E
  · exact Convexity.isolated he p hp
  filter_upwards [h.isOpen_compl.mem_nhds hp] with y hy
  exact fun ey => (hy ey).elim

theorem infinite_discrete [T1Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (hk : IsClosed K) (hn : ¬IsCompact K) :
    ∃ E ⊆ K, IsClosed E ∧ _root_.IsDiscrete E ∧ E.Infinite := by
  obtain ⟨D,i,hd,h,g,hg⟩ := Convexity.unbounded_on hk hn
  refine ⟨D,i,hd,h,fun d => ?_⟩
  have := d.to_subtype
  obtain ⟨r,hr⟩ := (Set.finite_range (fun x => ‖g x‖)).bddAbove
  obtain ⟨y,hy⟩ := hg r
  exact hy.not_ge (hr (mem_range_self y))

variable (a : Atlas A)
include a

theorem infinite_in_hull (hk : IsCompact K) (i : E ⊆ A.hull K) (h : Isolated E)
    (hi : E.Infinite) : ¬FiniteH a.scalars (A.vanishingIdeal E) 1 := by
  have : Infinite E := infinite_coe_iff.mpr hi
  let e : ℕ × ℕ → E := Infinite.natEmbedding E ∘ Nat.pairEquiv
  have he : Function.Injective e := (Infinite.natEmbedding E).injective.comp Nat.pairEquiv.injective
  let _ := complexModule a.scalars (A.vanishingIdeal E) 1
  apply infinite_test ((obstruction a h).comp ((insert e).comp growth))
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨s,hs⟩ := (obstruction_zero a h (insert e (growth v))).mp hv
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (A.continuous s).continuousOn
  apply growth_zero v r
  intro z
  rw [← insert_at he (growth v) z,← hs]
  exact i (e z).property s r hr

theorem convex_of_finite [T1Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (h : ∀ E : Set X, IsClosed E → _root_.IsDiscrete E →
      FiniteH a.scalars (A.vanishingIdeal E) 1) : Convexity.Convex A := by
  intro K hk
  by_contra hn
  obtain ⟨D,i,hd,d,hi⟩ := infinite_discrete (A.hull_closed K) hn
  exact infinite_in_hull a hk i (isolated_of hd d) hi (h D hd d)
end Oka.Grauert.Leray
