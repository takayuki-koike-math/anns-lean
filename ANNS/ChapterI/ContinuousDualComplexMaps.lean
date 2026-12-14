module

public import ANNS.ChapterI.ContinuousDualComplex

/-! # Continuous cochain maps induce maps on actual strong-dual quotients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Function

namespace ANNS.ContinuousDualComplex

variable {C D : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    [∀ p,TopologicalSpace (D p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (δ : ∀ p,D p →L[ℂ] D (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0) (hδ : ∀ p,(δ (p+1)).comp (δ p)=0)
    (f : ∀ p,C p →L[ℂ] D p)
    (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η))

local instance instContinuousDualMapsCAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance instContinuousDualMapsCModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module
local instance instContinuousDualMapsDAdd (p : ℕ) : AddCommGroup (cycles δ p) := (cycles δ p).addCommGroup
local instance instContinuousDualMapsDModule (p : ℕ) : Module ℂ (cycles δ p) := (cycles δ p).module

def transpose (p : ℕ) : Current (C := D) p →L[ℂ] Current (C := C) p := Distribution.extend (f p)

omit hd hδ in
include hf in
theorem transpose_differential (p : ℕ) (T : Current (C := D) (p+1)) :
    differential d p (transpose f (p+1) T)=transpose f p (differential δ p T) := by
  apply ContinuousLinearMap.ext
  intro η
  change T (f (p+1) (d p η))=T (δ p (f p η))
  rw [hf]

omit hd hδ in
include hf in
theorem transpose_mem_cycles (p : ℕ) (T : cycles δ p) : transpose f p T.val ∈ cycles d p := by
  cases p with
  | zero => trivial
  | succ p =>
    change differential d p (transpose f (p+1) T.val)=0
    rw [transpose_differential d δ f hf,
      show differential δ p T.val=0 from T.property,map_zero]

def transposeCycles (p : ℕ) : cycles δ p →ₗ[ℂ] cycles d p where
  toFun T := ⟨transpose f p T.val,transpose_mem_cycles d δ f hf p T⟩
  map_add' T S := Subtype.ext ((transpose f p).map_add T.val S.val)
  map_smul' z T := Subtype.ext ((transpose f p).map_smul z T.val)

theorem transpose_boundary (p : ℕ) (T : Current (C := D) (p+1)) :
    transposeCycles d δ f hf p (boundary δ hδ p T)=boundary d hd p (transpose f (p+1) T) :=
  Subtype.ext (transpose_differential d δ f hf p T).symm

theorem transpose_range (p : ℕ) : (boundary δ hδ p).range ≤
    (boundary d hd p).range.comap (transposeCycles d δ f hf p) := by
  rintro _ ⟨T,rfl⟩
  exact ⟨transpose f (p+1) T,(transpose_boundary d δ hd hδ f hf p T).symm⟩

def cohomologyMap (p : ℕ) : Cohomology δ hδ p →ₗ[ℂ] Cohomology d hd p :=
  (boundary δ hδ p).range.mapQ (boundary d hd p).range (transposeCycles d δ f hf p)
    (transpose_range d δ hd hδ f hf p)

theorem cohomologyMap_classOf (p : ℕ) (T : cycles δ p) :
    cohomologyMap d δ hd hδ f hf p (classOf δ hδ p T)=
      classOf d hd p (transposeCycles d δ f hf p T) := rfl

variable (g : ∀ p,D p →L[ℂ] C p)
    (hg : ∀ p η,d p (g p η)=g (p+1) (δ p η))

theorem cohomologyMap_inverse (hfg : ∀ p η,f p (g p η)=η) (p : ℕ) (c : Cohomology δ hδ p) :
    cohomologyMap δ d hδ hd g hg p (cohomologyMap d δ hd hδ f hf p c)=c := by
  obtain ⟨T,rfl⟩ := classOf_surjective δ hδ p c
  rw [cohomologyMap_classOf,cohomologyMap_classOf]
  congr 1
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro η
  change T.val (f p (g p η))=T.val η
  rw [hfg]

def cohomologyEquiv (hfg : ∀ p η,f p (g p η)=η) (hgf : ∀ p η,g p (f p η)=η) (p : ℕ) :
    Cohomology δ hδ p ≃ₗ[ℂ] Cohomology d hd p :=
  { cohomologyMap d δ hd hδ f hf p with
    invFun := cohomologyMap δ d hδ hd g hg p
    left_inv := cohomologyMap_inverse d δ hd hδ f hf g hg hfg p
    right_inv := cohomologyMap_inverse δ d hδ hd g hg f hf hgf p }

end ANNS.ContinuousDualComplex
