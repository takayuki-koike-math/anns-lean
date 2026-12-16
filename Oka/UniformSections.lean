module

public import Oka.UniformRelations
public import Oka.GeneratorLocus

/-! One neighbourhood works for all sections of a coherent sheaf which vanish as germs at the centre. This is a local statement on reduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {M N : SheafOfModules.{0} A.R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (hM : Coherent A.R M)
include a hM

theorem sections (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∀ s : Sec M U, ComplexStalk.germ a.scalars M hp s = 0 → rst M i s = 0 := by
  obtain ⟨C⟩ := charts a hM
  obtain ⟨r,hr,i⟩ := C.cover U p hp
  obtain ⟨V,j,hv,e⟩ := rows a.scalars (C.g r) a hr
  refine ⟨V,j.trans i,hv,fun s hs => ?_⟩
  obtain ⟨b,hb⟩ := C.onto r (rst M i s)
  rw [← rst_rst M j i,← hb,lin_cut]
  apply e
  rw [hb,ComplexStalk.at_res]
  exact hs

theorem identity (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∀ s t : Sec M U, ComplexStalk.germ a.scalars M hp s = ComplexStalk.germ a.scalars M hp t →
        rst M i s = rst M i t := by
  obtain ⟨V,i,hv,e⟩ := sections a hM hp
  refine ⟨V,i,hv,fun s t h => ?_⟩
  obtain ⟨W,hw,j,l,eq⟩ := ComplexStalk.common h
  have sub {L : Opens X} (r : L ≤ U) : rst M r (s-t) = rst M r s - rst M r t := map_sub _ _ _
  have ht : ComplexStalk.germ a.scalars M hp (s - t) = 0 := by
    rw [← ComplexStalk.at_res a.scalars j hw,sub,eq,sub_self,ComplexStalk.at_zero]
  have hz := e (s - t) ht
  rwa [sub,sub_eq_zero] at hz

omit hM in
theorem functions (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∀ s : Coeff A.R U, StalkRing.germ A.R hp s = 0 → ρ A.R i s = 0 := by
  obtain ⟨V,i,hv,k⟩ := sections a a.coherent hp
  exact ⟨V,i,hv,fun s hs => k s ((LocalRank.unit_zero a.scalars s hp).mpr hs)⟩
end Oka.Grauert.Uniformity
