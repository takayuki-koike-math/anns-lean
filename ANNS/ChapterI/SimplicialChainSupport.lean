module

public import ANNS.ChapterI.SimplicialChainGenerators
public import ANNS.ChapterI.SubcomplexChainEmbedding

/-! # Support predicates on actual finite integer chains

The span of specified simplex generators agrees with the image of an
actual simplicial subcomplex. This also accommodates geometric predicates,
such as a mesh bound, which need not form a simplicial subcomplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SimplicialChains

universe u v
variable (X : SSet.{u}) (n : ℕ)

def supported (P : X _⦋n⦌ → Prop) : Submodule ℤ (Chain X n) :=
  Submodule.span ℤ (generator X '' {s | P s})

theorem generator_supported (P : X _⦋n⦌ → Prop) {s : X _⦋n⦌} (hs : P s) :
    generator X s ∈ supported X n P := Submodule.subset_span ⟨s,hs,rfl⟩

theorem supported_le (P : X _⦋n⦌ → Prop) (Q : Submodule ℤ (Chain X n))
    (h : ∀ s,P s → generator X s ∈ Q) : supported X n P ≤ Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

theorem supported_mono {P Q : X _⦋n⦌ → Prop} (h : ∀ s,P s → Q s) :
    supported X n P ≤ supported X n Q :=
  supported_le X n P _ (fun s hs ↦ generator_supported X n Q (h s hs))

theorem map_supported {M : Type v} [AddCommGroup M] [Module ℤ M]
    (P : X _⦋n⦌ → Prop) (Q : Submodule ℤ M) (f : Chain X n →ₗ[ℤ] M)
    (h : ∀ s,P s → f (generator X s) ∈ Q) {x : Chain X n}
    (hx : x ∈ supported X n P) : f x ∈ Q :=
  (supported_le X n P (Q.comap f) h) hx

theorem all_supported (x : Chain X n) : x ∈ supported X n (fun _ ↦ True) :=
  SimplicialCochains.chains_mem_of_generators X n _ (fun _ ↦ generator_supported X n _ trivial) x

theorem generator_subcomplex (A : X.Subcomplex) {s : X _⦋n⦌} (hs : s ∈ A.obj _) :
    generator X s ∈ SubcomplexChains.chains A n := by
  refine ⟨generator (A : SSet) ⟨s,hs⟩,?_⟩
  exact pushforward_generator A.ι n ⟨s,hs⟩

theorem supported_subcomplex (A : X.Subcomplex) :
    supported X n (fun s ↦ s ∈ A.obj _)=SubcomplexChains.chains A n := by
  apply le_antisymm
  · exact supported_le X n _ _ (fun _ hs ↦ generator_subcomplex X n A hs)
  · rintro _ ⟨x,rfl⟩
    have h : ∀ y : Chain (A : SSet) n,
        pushforward A.ι n y ∈ supported X n (fun s ↦ s ∈ A.obj _) := by
      apply SimplicialCochains.chains_mem_of_generators (A : SSet) n
        ((supported X n (fun s ↦ s ∈ A.obj _)).comap (pushforward A.ι n))
      intro s
      change pushforward A.ι n (generator (A : SSet) s) ∈ supported X n (fun s ↦ s ∈ A.obj _)
      rw [pushforward_generator]
      exact generator_supported X n _ s.property
    exact h x

end ANNS.SimplicialChains
