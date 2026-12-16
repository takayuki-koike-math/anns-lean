module

public import Oka.UniformSubmodule

/-! A subsheaf locally spanned by global sections of a coherent module is coherent. Its quotient is coherent as well. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (s : T → Sec M ⊤)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem chosen (e : I → T) (V : Opens X)
    (h : ∀ x ∈ V, spanOf c s x = spanOf c (s ∘ e) x) :
    Thickening.Generates (generated c s) (fun i => rst _ (le_top (a := V)) (generator c s (e i))) := by
  apply generates_of_germs c
  intro x hx
  let N := generated c s
  let _ := structureAt c N x
  let _ := structureAt c M x
  let r := generator c s ∘ e
  let f := FormalComparison.linear c x (embed c s)
  have hi : Function.Injective f := ComplexStalk.injective c (embed c s) x
  have he : germs c (fun i => rst N le_top (r i)) hx =
      germs c r (show x ∈ (⊤ : Opens X) from trivial) :=
    funext fun i => ComplexStalk.at_res _ _ _ _
  change Submodule.span (stalk R x) (range (germs c (fun i => rst N le_top (r i)) hx)) = ⊤
  rw [he]
  apply eq_top_iff.mpr
  intro z _
  have hz : f z ∈ spanOf c (s ∘ e) x := by
    rw [← h x hx,← stalk_range]
    exact LinearMap.mem_range_self f z
  have hz' : f z ∈ (spanOf c r x).map f := by
    rw [spanOf,image_span]
    exact hz
  obtain ⟨w,hw,hw'⟩ := hz'
  exact hi hw' ▸ hw

variable (hM : Coherent R M)
include D a hM

theorem finite_type : (generated c s).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  obtain ⟨F,h⟩ := locally_finite D c a hM s p
  obtain ⟨V,i,o,hp⟩ := mem_nhds_iff.mp h
  exact ⟨⟨V,o⟩,hp,F,inferInstance,_,chosen c s Subtype.val _ (fun _ hx => i hx)⟩

theorem coherent : Coherent R (generated c s) :=
  coherent_of_mono R (embed c s) (finite_type D c a s hM) hM

theorem quotient_coherent : Coherent R (cokernel (embed c s)) :=
  cokernel_coherent (embed c s) (finite_type D c a s hM) hM
end Oka.Grauert.Uniformity
