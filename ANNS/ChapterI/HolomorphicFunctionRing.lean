module

public import ANNS.ChapterI.EntireNonNoetherian
public import ANNS.ChapterI.EvaluationIdeal

/-! # The actual ring of holomorphic functions on an open subset of C

Functions are functions on the subtype U. The image construction identifies
all total extensions with the same restriction, so values outside U are absent.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.HolomorphicFunctionRing

def differentiableOnRing (U : Set ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f U}
  zero_mem' := differentiableOn_const _
  one_mem' := differentiableOn_const _
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  neg_mem' := fun hf ↦ hf.neg

def restrict (U : Set ℂ) : (ℂ → ℂ) →+* (U → ℂ) where
  toFun f z := f z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ring (U : Set ℂ) : Subring (U → ℂ) := (differentiableOnRing U).map (restrict U)

theorem mem_ring_iff {U : Set ℂ} (f : U → ℂ) :
    f ∈ ring U ↔ ∃ g : ℂ → ℂ,DifferentiableOn ℂ g U ∧ ∀ z : U,g z=f z := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,fun z ↦ congrFun he z⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,funext he⟩

theorem mem_ring_iff_analytic {U : Set ℂ} (hU : IsOpen U) (f : U → ℂ) :
    f ∈ ring U ↔ ∃ g : ℂ → ℂ,AnalyticOnNhd ℂ g U ∧ ∀ z : U,g z=f z := by
  simp only [mem_ring_iff,Complex.analyticOnNhd_iff_differentiableOn hU]

def ofDifferentiableOn {U : Set ℂ} (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) : ring U :=
  ⟨fun z ↦ f z,⟨f,hf,rfl⟩⟩

def evaluation {U : Set ℂ} (z : U) : ring U →+* ℂ :=
  (Pi.evalRingHom (fun _ : U ↦ ℂ) z).comp (ring U).subtype

@[simp] theorem evaluation_ofDifferentiableOn {U : Set ℂ} (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (z : U) : evaluation z (ofDifferentiableOn f hf)=f z := rfl

def ofEntire {U : Set ℂ} (f : EntireNonNoetherian.Entire) : ring U :=
  ofDifferentiableOn f.1 f.2.differentiableOn

end ANNS.HolomorphicFunctionRing
