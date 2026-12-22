module

public import ANNSUedaBridge.FormalIVScalarRelations

/-! # ANNS IV.2.16. Presentations regarded over the original ring -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


namespace Scalar
open FormalSpace.Completed.Division
variable {A C : Type} [CommRing A] [CommRing C] {I K : Type} [Fintype I] [Fintype K]
variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
variable (f : A →+* C) (u : M →+ N) (act : ∀ a z, u (a • z) = f a • u z)

include act

theorem direct_span (hf : Surjective f) (hu : Injective u) {s : I → M}
    (g : Submodule.span C (range (u ∘ s)) = ⊤) :
    Submodule.span A (range s) = ⊤ := by
  rw [← range_linMap,LinearMap.range_eq_top] at g ⊢
  intro z
  obtain ⟨b,e⟩ := g (u z)
  choose a p using fun i => hf (b i)
  refine ⟨a,hu ?_⟩
  rw [row_map f u act,show f ∘ a = b from funext p,e]

theorem direct_relations (hf : Surjective f) (hu : Injective u)
    {s : I → M} {r : K → I → A}
    (p : LinearMap.ker (linMap (A := C) (u ∘ s)) =
      Submodule.span C (range (fun k => f ∘ r k))) :
    LinearMap.ker (linMap (A := A) s) =
      Submodule.span A (range r) ⊔ RingHom.ker f • (⊤ : Submodule A (I → A)) := by
  have v (z : I → A) : z ∈ LinearMap.ker (linMap (A := A) s) ↔
      f ∘ z ∈ Submodule.span C (range (fun k => f ∘ r k)) := by
    rw [← p,LinearMap.mem_ker,LinearMap.mem_ker,← row_map f u act,
      ← map_zero u,hu.eq_iff]
  have q (a : I → A) : a ∈ RingHom.ker f • (⊤ : Submodule A (I → A)) ↔
      ∀ i, a i ∈ RingHom.ker f := by
    simpa only [ModuleTower.part,Nat.zero_add,pow_one] using
      (mem_part (I := RingHom.ker f) (n := 0) a)
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr ?_) ?_)
  · intro a t
    rw [v,← range_linMap] at t
    obtain ⟨c,b⟩ := t
    obtain ⟨w,l,m⟩ := lift_combination f hf r a c b
    exact Submodule.mem_sup.mpr ⟨w,l,a-w,(q _).mpr m,add_sub_cancel _ _⟩
  · rintro _ ⟨j,rfl⟩
    exact (v _).mpr (Submodule.subset_span (mem_range_self j))
  · intro a h
    have z : f ∘ a = 0 := funext fun i => (q _).mp h i
    rw [v,z]
    exact Submodule.zero_mem _

end Scalar

end ANNS.ChapterIV.SteinLimit
