module

public import ANNSUedaBridge.FormalIVEquations

/-! # ANNS IV.2.14–15. Uniformly chosen generators for the relations after flat restriction -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι κ : Type*} [Fintype κ]

def columns (f : R →+* S) (v : κ → ι → R) : Submodule S (ι → S) :=
  Submodule.span S (range (fun j => f ∘ v j))

theorem mem_columns (f : R →+* S) (v : κ → ι → R) (x : ι → S) :
    x ∈ columns f v ↔ ∃ y : κ → S, ∑ j, y j • (f ∘ v j) = x :=
  Submodule.mem_span_range_iff_exists_fun S

theorem column_mem (f : R →+* S) {v : κ → ι → R}
    {z : ι → R} (h : z ∈ Submodule.span R (range v)) : f ∘ z ∈ columns f v := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp h
  apply (mem_columns f v _).mpr
  refine ⟨f ∘ c,?_⟩
  funext i
  simp only [comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]

variable [Fintype ι]

theorem generated_mem {f : R →+* S} {a : ι → R} {x : ι → S}
    (h : Generated f a x) {v : κ → ι → R}
    (hv : (row a).ker ≤ Submodule.span R (range v)) : x ∈ columns f v := by
  obtain ⟨k,c,y,hc,rfl⟩ := h
  exact sum_mem fun j _ => (columns f v).smul_mem (y j) (column_mem f (hv
    (LinearMap.mem_ker.mpr (hc j))))

theorem generated_of_mem {f : R →+* S} {a : ι → R} {x : ι → S}
    {k : ℕ} {v : Fin k → ι → R} (h : x ∈ columns f v)
    (hv : Submodule.span R (range v) ≤ (row a).ker) : Generated f a x := by
  obtain ⟨y,hy⟩ := (mem_columns _ _ _).mp h
  exact ⟨k,v,y,fun j => LinearMap.mem_ker.mp
    (hv (Submodule.subset_span (show v j ∈ range v from ⟨j,rfl⟩))),hy.symm⟩

/-- A single set of columns over the compact ring works after every flat restriction. -/
theorem columns_ker {f : R →+* S} (flat : f.Flat) {v : κ → ι → R} {a : ι → R}
    (gen : Submodule.span R (range v) = (row a).ker) :
    columns f v = (row (f ∘ a)).ker := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j,rfl⟩
    have hj : v j ∈ (row a).ker := gen ▸ Submodule.subset_span
      (show v j ∈ range v from ⟨j,rfl⟩)
    rw [LinearMap.mem_ker] at hj
    exact LinearMap.mem_ker.mpr ((row_natural f a (v j)).symm.trans (by rw [hj,map_zero]))
  · exact fun _ hx => generated_mem (flat_generates flat (LinearMap.mem_ker.mp hx)) gen.ge

theorem finite_columns [IsNoetherianRing R] (a : ι → R) :
    ∃ (k : ℕ) (v : Fin k → ι → R), Submodule.span R (range v) = (row a).ker :=
  Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian _)

end ANNS.ChapterIV.SteinLimit
