module

public import Oka.AnalyticRelators

/-! Finite generation at a point extends to an open neighbourhood by lifting finitely many germs of equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


theorem representatives (v : I → G c M p) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (s : I → Sec M V), germs c s hv = v := by
  choose W i hw t ht using fun l => ComplexStalk.repr (v l) hp
  obtain ⟨V,k,hv,j⟩ := Thickening.refine_all hp hw
  exact ⟨V,k,hv,fun l => rst M (j l) (t l),funext fun l => (at_res c (j l) hv _).trans (ht l)⟩

theorem span_local (s : I → Sec M U) (hp : p ∈ U)
    (hs : generates c M p (germs c s hp)) (i : V ≤ U) (hv : p ∈ V) (x : Sec M V) :
    ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ rst M j x ∈ spanAt M s (j.trans i) := by
  let _ := structureAt c M p
  dsimp only [generates] at hs
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at hs
  obtain ⟨a,ha⟩ := hs (ComplexStalk.germ c M hv x)
  obtain ⟨Z,l,hz,d,hd⟩ := Locality.represent_family a hv
  have e := (combine_germs c s (l.trans i) hz d).symm
  rw [show StalkRing.germ S hz ∘ d = a from funext hd] at e
  obtain ⟨W,hw,j,k,he⟩ := ComplexStalk.common (e.trans ha)
  rw [rst_sum] at he
  refine ⟨W,k,hw,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨cut j d,?_⟩⟩
  simpa only [rst_smul,rst_rst,cut] using he

include c in
theorem generates_of_germs (h : ∀ (y : Y) (hy : y ∈ U),
    generates c M y (germs c s hy)) : Generates M s :=
  fun i x y hy => span_local c s (i hy) (h y (i hy)) i hy x

theorem near_generates (hM : M.IsFiniteType) (hp : p ∈ U)
    (h : generates c M p (germs c s hp)) :
    ∃ (W : Opens Y) (j : W ≤ U), p ∈ W ∧ Generates M (fun k => rst M j (s k)) := by
  obtain ⟨Z,hz,J,fJ,g,hg⟩ := generating hM p
  let A := Z ⊓ U
  let a : A ≤ Z := inf_le_left
  let d : A ≤ U := inf_le_right
  let ha : p ∈ A := ⟨hz,hp⟩
  choose V j hv hj using fun l => span_local c s hp h d ha (rst M a (g l))
  obtain ⟨W,k,hw,u⟩ := Thickening.refine_all ha hv
  have he (l : J) : rst M (k.trans a) (g l) ∈ spanAt M s (k.trans d) := by
    simpa only [rst_rst] using span_cut (hj l) (u l)
  refine ⟨W,k.trans d,hw,?_⟩
  intro T t x y hy
  obtain ⟨B,z,hb,hx⟩ := hg (t.trans (k.trans a)) x y hy
  refine ⟨B,z,hb,?_⟩
  simp only [spanAt,rst_rst]
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨l,rfl⟩
  have eq := span_cut (he l) (z.trans t)
  simp only [rst_rst] at eq
  exact eq

end Oka.Grauert.LocalRank
