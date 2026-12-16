module

public import Oka.ProductAtlas

/-! The germ test characterizes honest sections and detects holomorphicity of maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}


theorem by_tests (a : Atlas A) (v : U → ℂ)
    (h : ∀ x : U, ∀ {I : Type} [Fintype I] {s : X → I → ℂ}, Test A x.val s →
      ∃ g : (I → ℂ) → ℂ, AnalyticAt ℂ g (s x) ∧
        ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, v ⟨y,hy⟩ = g (s y)) :
    ∃ t : Coeff A.R U, ∀ x : U, A.ev x t = v x := by
  let F : X → ℂ := fun x => if hx : x ∈ U then v ⟨x,hx⟩ else 0
  have e (x : U) : F x.val = v x := dite_eq_left x.property
  suffices d : ∃ t : Coeff A.R U, ∀ x : U, A.ev x t = F x.val by
    obtain ⟨t,ht⟩ := d
    exact ⟨t,fun x => (ht x).trans (e x)⟩
  apply A.glue
  intro x hx
  obtain ⟨W,j,hw,hW⟩ := a x U hx
  let y : W := ⟨x,hw⟩
  let B := onOpen A W
  obtain ⟨I,fi,s,P,hp,t⟩ := IsStein.coordinates hW y
  obtain ⟨g,hg,eg⟩ := h ⟨x,hx⟩ (test_on_open s y (t.repr y hp))
  have h' : AnalyticAt ℂ g (B.tuple s y) := by rw [← extend_on (B.tuple s) y]; exact hg
  have u : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ g (B.tuple s z) ∧ v ⟨z.val,j z.property⟩ = g (B.tuple s z) := by
    filter_upwards [((B.tuple_cont s).tendsto y).eventually h'.eventually_analyticAt,
      (continuous_subtypeVal.tendsto y).eventually eg] with z hz he
    exact ⟨hz,(he _).trans (congrArg g (extend_on _ z))⟩
  obtain ⟨D,hd,ho,hy⟩ := mem_nhds_iff.mp u
  let R : Opens W := ⟨D,ho⟩
  obtain ⟨w,hw⟩ := IsStein.calculus hW s R g (fun _ h => (hd h).1)
  refine ⟨up W R,(up_le W).trans j,(up_mem W y).mpr hy,w,?_⟩
  rintro ⟨_,z,hz,rfl⟩
  exact (hw ⟨z,hz⟩).trans ((hd hz).2.symm.trans (e ⟨z.val,j z.property⟩).symm)

theorem pull_tuple {f : TopCat.of Z ⟶ TopCat.of X} (u : Map C A f)
    {z : Z} (h : f z ∈ U) (s : I → (onOpen A U).Global) {r : Z → K → ℂ}
    (t : Test C z r) :
    ∃ g : (K → ℂ) → I → ℂ, AnalyticAt ℂ g (r z) ∧
      ∀ᶠ y in 𝓝 z, extend U ((onOpen A U).tuple s) (f y) = g (r y) := by
  have h' : z ∈ pre f (up U ⊤) := up_top U h
  choose l hl el using fun i => t.rep h' (pull u.ringMap _ (s i))
  refine ⟨fun x i => l i x,AnalyticAt.pi hl,?_⟩
  filter_upwards [(pre f U).isOpen.mem_nhds h,eventually_all.mpr el] with y hy e
  let x : U := ⟨f y,hy⟩
  refine (extend_on _ x).trans (funext fun i => ?_)
  let w : pre f (up U ⊤) := ⟨y,up_top U hy⟩
  exact (u.ev (s i) w).symm.trans (e i w.property)
end Oka.Grauert.Cartesian
