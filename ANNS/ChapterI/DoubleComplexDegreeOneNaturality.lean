module

public import ANNS.ChapterI.DoubleComplexDegreeOneTotal

/-! # Naturality of the Appendix A.1 degree-one edge comparison

A genuine morphism of the six-term diagrams induces maps on both edge
quotients. The comparison commutes with these maps independently of the
chosen linear sections. No compatibility of those choices is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.DoubleComplexDegreeOne

variable {A B C D E F A' B' C' D' E' F' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']
    [AddCommGroup C'] [Module ℂ C'] [AddCommGroup D'] [Module ℂ D']
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']

structure Morphism (K : Diagram A B C D E F) (L : Diagram A' B' C' D' E' F') where
  a : A →ₗ[ℂ] A'
  b : B →ₗ[ℂ] B'
  c : C →ₗ[ℂ] C'
  d : D →ₗ[ℂ] D'
  e : E →ₗ[ℂ] E'
  f : F →ₗ[ℂ] F'
  h₀ : ∀ u,L.h₀ (a u)=b (K.h₀ u)
  v₀ : ∀ u,L.v₀ (a u)=c (K.v₀ u)
  h₁ : ∀ u,L.h₁ (b u)=d (K.h₁ u)
  vB : ∀ u,L.vB (b u)=e (K.vB u)
  hC : ∀ u,L.hC (c u)=e (K.hC u)
  v₁ : ∀ u,L.v₁ (c u)=f (K.v₁ u)

namespace Morphism
variable {K : Diagram A B C D E F} {L : Diagram A' B' C' D' E' F'} (φ : Morphism K L)

def bottomCycles : K.bottomCycles →ₗ[ℂ] L.bottomCycles :=
  (φ.b.comp K.bottomCycles.subtype).codRestrict _ (fun u ↦ by
    constructor
    · change L.h₁ (φ.b u.val)=0
      rw [φ.h₁,u.property.1,map_zero]
    · change L.vB (φ.b u.val)=0
      rw [φ.vB,u.property.2,map_zero])

def topCycles : K.topCycles →ₗ[ℂ] L.topCycles :=
  (φ.c.comp K.topCycles.subtype).codRestrict _ (fun u ↦ by
    constructor
    · change L.v₁ (φ.c u.val)=0
      rw [φ.v₁,u.property.1,map_zero]
    · change L.hC (φ.c u.val)=0
      rw [φ.hC,u.property.2,map_zero])

theorem bottom_boundary (u : K.v₀.ker) : φ.bottomCycles (K.bottomBoundary u) ∈ L.bottomBoundary.range := by
  have hu : φ.a u.val ∈ L.v₀.ker := by
    change L.v₀ (φ.a u.val)=0
    rw [φ.v₀,u.property,map_zero]
  exact ⟨⟨φ.a u.val,hu⟩,Subtype.ext (φ.h₀ u.val)⟩

theorem top_boundary (u : K.h₀.ker) : φ.topCycles (K.topBoundary u) ∈ L.topBoundary.range := by
  have hu : φ.a u.val ∈ L.h₀.ker := by
    change L.h₀ (φ.a u.val)=0
    rw [φ.h₀,u.property,map_zero]
  exact ⟨⟨φ.a u.val,hu⟩,Subtype.ext (φ.v₀ u.val)⟩

def bottomMap : K.BottomH1 →ₗ[ℂ] L.BottomH1 :=
  K.bottomBoundary.range.mapQ L.bottomBoundary.range φ.bottomCycles (by
    rintro _ ⟨u,rfl⟩
    exact φ.bottom_boundary u)

def topMap : K.TopH1 →ₗ[ℂ] L.TopH1 :=
  K.topBoundary.range.mapQ L.topBoundary.range φ.topCycles (by
    rintro _ ⟨u,rfl⟩
    exact φ.top_boundary u)

theorem comparison_natural (hK : K.h₀.range=K.h₁.ker) (hL : L.h₀.range=L.h₁.ker)
    (q : K.BottomH1) :
    L.comparison hL (φ.bottomMap q)=φ.topMap (K.comparison hK q) := by
  obtain ⟨x,rfl⟩ := K.bottomBoundary.range.mkQ_surjective q
  exact L.comparison_representative hL (φ.bottomCycles x) (φ.a (K.liftBottom hK x))
    (by change L.h₀ (φ.a (K.liftBottom hK x))=φ.b x.val; rw [φ.h₀,K.liftBottom_apply])
    (φ.topCycles (K.comparisonCycles hK x)) (by
      change φ.c (-K.v₀ (K.liftBottom hK x))= -L.v₀ (φ.a (K.liftBottom hK x))
      rw [map_neg,φ.v₀])

theorem comparisonEquiv_natural
    (hK : K.h₀.range=K.h₁.ker) (vK : K.v₀.range=K.v₁.ker)
    (hL : L.h₀.range=L.h₁.ker) (vL : L.v₀.range=L.v₁.ker) (q : K.BottomH1) :
    L.comparisonEquiv hL vL (φ.bottomMap q)=φ.topMap (K.comparisonEquiv hK vK q) :=
  φ.comparison_natural hK hL q

end Morphism
end ANNS.DoubleComplexDegreeOne
