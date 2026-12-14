module

public import ANNS.ChapterI.SubdivisionVertexHomotopy

/-! # Naturality of the concrete subdivision and correction operators

A map which preserves the chosen centers commutes with both operators.
Affine maps preserve barycenters, so this applies to affine face maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.VertexTuples

open SimplicialChains SimplicialCochains
universe u
variable {V W : Type u} (f : V → W)

theorem pushforward_cone (v : V) (n : ℕ) (x : Chains V n) :
    pushforward (map f) (n+1) (cone V v n x)=
      cone W (f v) n (pushforward (map f) n x) := by
  suffices h : (pushforward (map f) (n+1)).comp (cone V v n)=
      (cone W (f v) n).comp (pushforward (map f) n) from
    congrArg (fun k : Chains V n →ₗ[ℤ] Chains W (n+1) ↦ k x) h
  apply SimplicialChains.linearMap_ext
  intro s
  simp only [LinearMap.comp_apply,cone_generator,pushforward_generator,map_apply]
  rw [Fin.comp_cons]

theorem tuple_pushforward_boundary (n : ℕ) (x : Chains V (n+1)) :
    pushforward (map f) n (boundary V n x)=boundary W n (pushforward (map f) (n+1) x) :=
  pushforward_boundary (map f) (n+1) n x

variable (cV : ∀ n : ℕ,(Fin (n+1) → V) → V)
    (cW : ∀ n : ℕ,(Fin (n+1) → W) → W)
    (hc : ∀ n s,f (cV n s)=cW n (f ∘ s))

include hc in
theorem pushforward_subdivision (n : ℕ) (x : Chains V n) :
    pushforward (map f) n (subdivision V cV n x)=
      subdivision W cW n (pushforward (map f) n x) := by
  suffices h : (pushforward (map f) n).comp (subdivision V cV n)=
      (subdivision W cW n).comp (pushforward (map f) n) from
    congrArg (fun k : Chains V n →ₗ[ℤ] Chains W n ↦ k x) h
  clear x
  induction n with
  | zero => rfl
  | succ n ih =>
    apply SimplicialChains.linearMap_ext
    intro s
    simp only [LinearMap.comp_apply,subdivision_generator,pushforward_generator,map_apply]
    rw [pushforward_cone]
    have hi := congrArg (fun k : Chains V n →ₗ[ℤ] Chains W n ↦
      k (boundary V n (generator (simplicial V) s))) ih
    change pushforward (map f) n (subdivision V cV n
      (boundary V n (generator (simplicial V) s)))=
      subdivision W cW n (pushforward (map f) n (boundary V n (generator (simplicial V) s))) at hi
    rw [hi,tuple_pushforward_boundary,pushforward_generator,map_apply,hc]

include hc in
theorem pushforward_correction (n : ℕ) (x : Chains V n) :
    pushforward (map f) (n+1) (correction V cV n x)=
      correction W cW n (pushforward (map f) n x) := by
  suffices h : (pushforward (map f) (n+1)).comp (correction V cV n)=
      (correction W cW n).comp (pushforward (map f) n) from
    congrArg (fun k : Chains V n →ₗ[ℤ] Chains W (n+1) ↦ k x) h
  clear x
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    apply SimplicialChains.linearMap_ext
    intro s
    simp only [LinearMap.comp_apply,correction_generator,pushforward_generator,map_apply]
    rw [pushforward_cone]
    simp only [map_sub]
    rw [pushforward_subdivision f cV cW hc]
    have hi := congrArg (fun k : Chains V n →ₗ[ℤ] Chains W (n+1) ↦
      k (boundary V n (generator (simplicial V) s))) ih
    change pushforward (map f) (n+1) (correction V cV n
      (boundary V n (generator (simplicial V) s)))=
      correction W cW n (pushforward (map f) n (boundary V n (generator (simplicial V) s))) at hi
    rw [hi,tuple_pushforward_boundary,pushforward_generator,map_apply,hc]

end ANNS.VertexTuples
