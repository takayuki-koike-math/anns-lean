module

public import ANNSUedaBridge.FormalModuleQuotient

/-! # ANNS IV.2.19. Spreading an Artin–Rees inclusion, one order at a time -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits

theorem comp_at (f : M ⟶ N) (g : N ⟶ P) (x : R.space) (z : At M x) :
    atMap (f ≫ g) x z = atMap g x (atMap f x z) :=
  TensorStalk.pointMap_comp (X := R.space.toRingedSpace) f g z

theorem range_near {D : ∀ y : R.space, Submodule (LocalRing R y) (At N y)}
    (t : Constraint.Local D) (f : M ⟶ N) (hm : LocallyFinitelyGenerated M)
    (l : ∀ z, atMap f x z ∈ D x) : ∀ᶠ y in 𝓝 x, ∀ z, atMap f y z ∈ D y := by
  obtain ⟨B,b,r,s,g⟩ := hm x
  have u (i : Fin r) : ∀ᶠ y in 𝓝 x, ∀ a : y ∈ B, atGerm N a (f.val.app (op B) (s i)) ∈ D y :=
    t.near b _ (by rw [← atGerm_map]; exact l _)
  filter_upwards [B.isOpen.mem_nhds b,eventually_all.mpr u] with y a v
  intro z
  obtain ⟨c,rfl⟩ := (spans s).mp g y a z
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,atGerm_map]
  exact (D y).smul_mem _ (v i a)

theorem bound_iff (h : IsComplexSpace R) (hj : J.IsCoherent) (hn : Coherent N)
    (f : M ⟶ N) (x : R.space) (m n : ℕ) :
    Bound (J.atPoint x) (atMap f x) m n ↔
      ∀ z, atMap (kernel.ι (f ≫ Powers.proj J N m)) x z ∈ Powers.condition J M n x := by
  have e (z : At M x) : atMap f x z ∈ part (J.atPoint x) (At N x) m ↔
      atMap (f ≫ Powers.proj J N m) x z = 0 := by
    rw [comp_at,Powers.proj_zero h hj hn]
  constructor
  · intro b z
    exact b _ ((e _).mpr ((kernelAt _ x _).mpr ⟨z,rfl⟩))
  · intro b z hz
    obtain ⟨u,rfl⟩ := (kernelAt _ x z).mp ((e z).mp hz)
    exact b u

/-- Both orders are fixed before passing to a neighborhood. No uniform
choice of an Artin–Rees constant is required. -/
theorem bound_near (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (hn : Coherent N) (f : M ⟶ N) [Mono f] (x : R.space) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ᶠ y in 𝓝 x, Bound (J.atPoint y) (atMap f y) m n := by
  let : IsNoetherianRing (LocalRing R x) := h.noetherian x
  let := finite_stalk hn.1 x
  obtain ⟨m,d,b⟩ := ModuleTower.bound (J.atPoint x) _ (at_injective f x) n
  have l := ker_coherent (f ≫ Powers.proj J N m) hm (Powers.quotient_coherent h hj hn m)
  have c := range_near (Powers.rows h hj hm.1 n).locality (kernel.ι _) l.1
    ((bound_iff h hj hn f x m n).mp b)
  exact ⟨m,d,c.mono fun y hy => (bound_iff h hj hn f y m n).mpr hy⟩

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
