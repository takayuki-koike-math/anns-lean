module

public import Oka.SectionGerms

/-! Finite generation at a single point of any restriction-stable family of tuples. No coherence of this family is required. -/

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


structure FamilyRow (U : Opens Y) (p : Y)
    (P : ∀ V : Opens Y, V ≤ U → Row B.R I V → Prop) where
  D : Opens Y
  i : D ≤ U
  mem : p ∈ D
  a : Row B.R I D
  eq : P D i a

theorem finite_rows (b : B.Calculus) (h : B.Represents c p)
    (P : ∀ V : Opens Y, V ≤ U → Row B.R I V → Prop)
    (hc : ∀ {V : Opens Y} (i : V ≤ U) (a : Row B.R I V), P V i a →
      ∀ {W : Opens Y} (j : W ≤ V), P W (j.trans i) (cut j a))
    (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L)
      (G : L → Row B.R I V), (∀ l, P V i (G l)) ∧
      ∀ (W : Opens Y) (j : W ≤ V), p ∈ W → ∀ a, P W (j.trans i) a →
        ∃ (T : Opens Y) (k : T ≤ W), p ∈ T ∧ ∃ d, mix G (k.trans j) d = cut k a := by
  let D := FamilyRow U p P
  choose g hg eg using fun (r : D) u => h r.D r.mem (r.a u)
  let x := B.tuple c p
  let F (r : D) (u : I) := germAt (g r u) x (hg r u)
  obtain ⟨m,t,ht⟩ := germ_span F
  obtain ⟨V,i,hv,k⟩ := refine_all hp (fun j => (t j).mem)
  let G (j : Fin m) := cut (k j) (t j).a
  refine ⟨V,i,hv,Fin m,inferInstance,G,fun j => hc _ _ (t j).eq (k j),?_⟩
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
