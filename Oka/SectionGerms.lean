module

public import Oka.ConstantSections
public import Oka.WeakStalk

/-! Noetherianity at one point via analytic coordinates. The representatives may have different domains. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R}
variable [Fintype I] [Fintype J] [Fintype L]
variable {c : J → B.Global}
open Second


theorem realize (b : B.Calculus) (c : J → B.Global) {g : I → (J → ℂ) → ℂ}
    (hg : ∀ i, AnalyticAt ℂ (g i) (B.tuple c p)) (hp : p ∈ U) :
    ∃ (V : Opens Y), V ≤ U ∧ p ∈ V ∧ ∃ a : Row B.R I V,
      ∀ i (x : V), B.ev x (a i) = g i (B.tuple c x) := by
  have h : ∀ᶠ x in 𝓝 p, ∀ i, AnalyticAt ℂ (g i) (B.tuple c x) :=
    eventually_all.mpr fun i => ((B.tuple_cont c).tendsto p).eventually (hg i).eventually_analyticAt
  obtain ⟨T,ht,ho,hx⟩ := mem_nhds_iff.mp h
  let V : Opens Y := U ⊓ ⟨T,ho⟩
  choose a ha using fun i => b c V (g i) (fun _ h => ht h.2 i)
  exact ⟨V,inf_le_left,⟨hp,hx⟩,a,ha⟩

theorem local_inverse (b : IsStein B) (hp : p ∈ U) (a : Coeff B.R U)
    (h : B.ev ⟨p,hp⟩ a ≠ 0) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧ ∃ d, d * ρ B.R i a = 1 := by
  obtain ⟨I,fi,s,V,hv,hc⟩ := b.coordinates p
  obtain ⟨g,hg,he⟩ := hc.repr p hv U hp a
  have hn : g (B.tuple s p) ≠ 0 := by rwa [← he.self_of_nhds hp]
  have ht : ∀ᶠ x in 𝓝 p, g (B.tuple s x) ≠ 0 :=
    (hg.continuousAt.comp (B.tuple_cont s).continuousAt).eventually_ne hn
  obtain ⟨T,hh,ho,hx⟩ := mem_nhds_iff.mp (he.and ht)
  let P : Opens Y := U ⊓ ⟨T,ho⟩
  obtain ⟨W,i,hw,z,hz⟩ := realize b.calculus s
    (g := fun _ : Unit => fun x => (g x)⁻¹) (fun _ => hg.inv hn) (show p ∈ P from ⟨hp,hx⟩)
  refine ⟨W,i.trans inf_le_left,hw,z (),B.ext ?_⟩
  intro y
  obtain ⟨e,ne⟩ := hh (i y.property).2
  rw [map_mul,map_one,hz,B.res,e,inv_mul_cancel₀ ne]

structure Relation (s : I → Sec N U) (p : Y) where
  D : Opens Y
  i : D ≤ U
  mem : p ∈ D
  a : Row B.R I D
  eq : Equation N s i a

variable {s : I → Sec N U}

theorem germ_span {T : Type} (F : T → I → HolGerm (J → ℂ)) :
    ∃ (m : ℕ) (t : Fin m → T), ∀ x : T, ∃ a : Fin m → HolGerm (J → ℂ),
      ∀ i, F x i = ∑ j, a j * F (t j) i := by
  let e := Fintype.equivFin I
  obtain ⟨m,t,h⟩ := Weak.finite_family (fun x i => F x (e.symm i))
  refine ⟨m,t,fun x => ?_⟩
  obtain ⟨a,ha⟩ := h x
  exact ⟨a,fun i => by simpa only [Equiv.symm_apply_apply] using ha (e i)⟩


theorem germ_generators (b : B.Calculus) (h : B.Represents c p) (s : I → Sec N U)
    (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L)
      (G : L → Row B.R I V), (∀ l, Equation N s i (G l)) ∧
      ∀ (W : Opens Y) (j : W ≤ V), p ∈ W → ∀ a, Equation N s (j.trans i) a →
        ∃ (T : Opens Y) (k : T ≤ W), p ∈ T ∧ ∃ d, mix G (k.trans j) d = cut k a := by
  let D := Relation s p
  choose g hg eg using fun (r : D) u => h r.D r.mem (r.a u)
  let x := B.tuple c p
  let F (r : D) (u : I) := germAt (g r u) x (hg r u)
  obtain ⟨m,t,ht⟩ := germ_span F
  obtain ⟨V,i,hv,k⟩ := refine_all hp (fun j => (t j).mem)
  let G (j : Fin m) := cut (k j) (t j).a
  refine ⟨V,i,hv,Fin m,inferInstance,G,fun j => Equation.restrict _ (t j).eq (k j),?_⟩
  intro W j hw a ha
  let r : D := ⟨W,j.trans i,hw,a,ha⟩
  obtain ⟨w,ew⟩ := ht r
  choose l hl el using fun v => exists_germAt_representative (w v) x
  have eq (u : I) : ∀ᶠ y in 𝓝 x, g r u y = ∑ v, l v y * g (t v) u y := by
    have h' (v) : AnalyticAt ℂ (fun y => l v y * g (t v) u y) x :=
      (hl v).mul (hg _ _)
    apply (germAt_eq_iff (hg _ _) (analytic_sum _ _ (fun j _ => h' j))).mp
    rw [germAt_sum _ _ h']
    refine (ew u).trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [← el v]
    rfl
  have good : ∀ᶠ y in 𝓝 p, ∀ u, ∀ hy : y ∈ W, B.ev ⟨y,hy⟩ (a u) =
      ∑ v, l v (B.tuple c y) * B.ev ⟨y,j hy⟩ (G v u) := by
    apply eventually_all.mpr
    intro u
    filter_upwards [((B.tuple_cont c).tendsto p).eventually (eq u),eg r u,
      eventually_all.mpr (fun v => eg (t v) u)] with y e e₁ e₂ hy
    refine (e₁ hy).trans (e.trans ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [G,cut,B.res,e₂]
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp good
  obtain ⟨T,k',ht',d,hd⟩ := realize b c hl
    (show p ∈ W ⊓ (⟨P,ho⟩ : Opens Y) from ⟨hw,hx⟩)
  refine ⟨T,k'.trans inf_le_left,ht',d,?_⟩
  funext u
  apply B.ext
  intro y
  simp only [mix,cut,map_sum,map_mul,hd,B.res]
  exact (hP (k' y.property).2 u (k' y.property).1).symm

end Oka.Grauert
