module

public import ANNSUedaBridge.FormalIVColumns

/-! # ANNS IV.2.16. Finite generation of the inverse image of a space of relations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

theorem finite_preimage {A C I : Type} [CommRing A] [CommRing C] [Fintype I]
    [IsNoetherianRing A] (f : A →+* C) (L : Submodule C (I → C)) :
    ∃ (r : ℕ) (b : Fin r → I → A),
      (∀ j, f ∘ b j ∈ L) ∧
        ∀ z : I → A, f ∘ z ∈ L → f ∘ z ∈ columns f b := by
  let t : (I → A) →ₛₗ[f] (I → C) := {
    toFun := fun z => f ∘ z
    map_add' := fun x y => funext fun i => map_add f (x i) (y i)
    map_smul' := fun c z => funext fun i => map_mul f c (z i) }
  obtain ⟨r,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (L.comap t))
  refine ⟨r,b,fun j => ?_,fun z hz => column_mem f (v := b) (hb.ge hz)⟩
  exact hb.le (Submodule.subset_span (mem_range_self j))

end ANNS.ChapterIV.SteinLimit
