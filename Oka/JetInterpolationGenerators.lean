module

public import Oka.JetInterpolationStalk

/-! Two finite generation lemmas. A subsheaf of a coherent sheaf has finitely generated individual stalks, and multiples by a common unit retain generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : ∀ y, Part c M y) (d : Remmert.Isolated E) (e : ∀ y ∉ E, P y = ⊤)
variable (b : Atlas B) (hM : Coherent S M) (hP : Bounded D c P)

include D b hM c in
theorem at_point (f : N ⟶ M) [Mono f] (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (n : ℕ) (s : Fin n → Sec N V),
      generates c N p (germs c s hv) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c N p
  let _ := structureAt c M p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c M p hM.1
  have := Module.Finite.of_injective (FormalComparison.linear c p f) (ComplexStalk.injective c f p)
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := stalk S p) (M := G c N p)
  obtain ⟨V,i,h,s,hs⟩ := LocalRank.representatives c v hp
  exact ⟨V,i,h,n,s,by rw [hs]; exact hv⟩

section
variable {R : Type} [Ring R] {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]
omit [Fintype I] [Fintype J]
theorem scaled (f : A →ₗ[R] B) (hi : Function.Injective f) (v : I → B) (s : J → A)
    (hg : Submodule.span R (range v) = ⊤) (z : R) (hz : IsUnit z)
    (e : ∀ i, ∃ j, f (s j) = z • v i) : Submodule.span R (range s) = ⊤ := by
  let L := Submodule.span R (range s)
  have he : ⊤ ≤ L.map f := by
    rw [← hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,h⟩ := e i
    have hv : z • v i ∈ L.map f := ⟨s j,Submodule.subset_span (mem_range_self j),h⟩
    obtain ⟨u,rfl⟩ := hz
    change v i ∈ L.map f
    simpa only [← mul_smul,Units.inv_mul,one_smul] using (L.map f).smul_mem (↑(u⁻¹) : R) hv
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨t,ht,h⟩ := he (show f a ∈ (⊤ : Submodule R B) from Submodule.mem_top)
  exact hi h ▸ ht
end

omit [Fintype I] [Fintype J] in
theorem enlarge (v : I → G c M p) (s : J → G c M p)
    (hg : generates c M p v) (e : ∀ i, ∃ j, s j = v i) : generates c M p s := by
  let _ := structureAt c M p
  apply eq_top_iff.mpr
  rw [← show Submodule.span (stalk S p) (range v) = ⊤ from hg]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact e i)
end Oka.Grauert.JetInterpolation
