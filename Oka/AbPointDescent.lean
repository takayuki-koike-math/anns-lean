module

public import Oka.AbPointExact

/-! Stalkwise factorization and a monicity test after an epimorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {Z : Type} [TopologicalSpace Z] {F G L D : AbSheaf Z}
variable (x : Z) (a : F ⟶ G) (b : G ⟶ L)

variable (u : F ⟶ L)

theorem kills (k : ∀ y : Z, ∀ z : V y F, map y a z = 0 → map y u z = 0) :
    kernel.ι a ≫ u = 0 := by
  apply AbPoint.ext
  intro y z
  rw [comp,zero]
  exact k y _ ((kernel_exact y a _).mpr ⟨z,rfl⟩)

def descend [Epi a] (k : ∀ y : Z, ∀ z : V y F, map y a z = 0 → map y u z = 0) : G ⟶ L :=
  Abelian.epiDesc a u (kills a u k)

@[reassoc]
theorem desc_comm [Epi a] (k : ∀ y : Z, ∀ z : V y F, map y a z = 0 → map y u z = 0) :
    a ≫ descend a u k = u := Abelian.comp_epiDesc a u _

theorem mono_of_kernel [Epi a] (t : G ⟶ L) (e : a ≫ t = u)
    (k : ∀ y : Z, ∀ z : V y F, map y u z = 0 → map y a z = 0) : Mono t := by
  apply (mono_iff t).mpr
  intro y
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨w,rfl⟩ := (epi_iff a).mp inferInstance y z
  exact k y w (by rw [← e,comp]; exact hz)
end Oka.Grauert.AbPoint
