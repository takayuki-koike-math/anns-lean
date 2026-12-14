module

public import ANNS.ChapterI.SimplicialChainSupport

/-! # Actual chains of a preimage subcomplex

A chain in a subcomplex lies in the preimage of a second subcomplex
exactly when its actual inclusion lies in that second chain submodule.
The converse uses the proved degreewise projection on simplex generators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SubcomplexChains
open SimplicialChains SimplicialCochains

universe u
variable {X : SSet.{u}} (A B : X.Subcomplex)

theorem degreeRetraction_generator (n : ℕ) (s : X _⦋n⦌) :
    (degreeRetraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom (generator X s)=
      if hs : s ∈ A.obj _ then generator (A : SSet) ⟨s,hs⟩ else 0 := by
  have h := congrArg (fun k : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integerComplex (A : SSet)).X n ↦
    k.hom (ULift.up 1)) (generator_retraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n s)
  split_ifs with hs
  · rw [dite_eq_left hs] at h
    exact h
  · rw [dite_eq_right hs] at h
    exact h

theorem retraction_mem_preimage (n : ℕ) {x : Chain X n} (hx : x ∈ chains B n) :
    (degreeRetraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom x ∈ chains (B.preimage A.ι) n := by
  rw [← supported_subcomplex] at hx
  apply map_supported X n _ (chains (B.preimage A.ι) n)
    (degreeRetraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom _ hx
  intro s hs
  rw [degreeRetraction_generator]
  split_ifs with hA
  · apply generator_subcomplex
    exact hs
  · exact Submodule.zero_mem _

theorem inclusion_mem_preimage_iff (n : ℕ) (x : Chain (A : SSet) n) :
    x ∈ chains (B.preimage A.ι) n ↔ ((inclusion A).f n).hom x ∈ chains B n := by
  constructor
  · intro hx
    rw [← supported_subcomplex] at hx
    apply map_supported (A : SSet) n _ (chains B n) ((inclusion A).f n).hom _ hx
    intro s hs
    change pushforward A.ι n (generator (A : SSet) s) ∈ chains B n
    rw [pushforward_generator]
    exact generator_subcomplex X n B hs
  · intro hx
    have h := retraction_mem_preimage A B n hx
    have he := congrArg (fun k : (integerComplex (A : SSet)).X n ⟶ (integerComplex (A : SSet)).X n ↦ k.hom x)
      (inclusion_retraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n)
    change (degreeRetraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom (((inclusion A).f n).hom x)=x at he
    rwa [he] at h

end ANNS.SubcomplexChains
