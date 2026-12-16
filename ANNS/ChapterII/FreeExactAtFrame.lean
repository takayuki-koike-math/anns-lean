module

public import ANNS.ChapterII.FreeExactRecover
public import ANNS.ChapterII.HomGermFrame

/-! # ANNS II.3.103, II.3.108. Test a local basis in the kernel by adjoining arbitrary lifts of a basis in the quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}

def AtFrame (v : I → sec M U) (hx : x ∈ U) : Prop :=
  LinearIndependent (X.presheaf.stalk x) (fun i ↦ germ M hx (v i)) ∧
    Submodule.span (X.presheaf.stalk x) (Set.range (fun i ↦ germ M hx (v i))) = ⊤

theorem atFrame_basis (v : I → sec M U) (hx : x ∈ U) :
    AtFrame v hx ↔ ∃ b : Module.Basis I (X.presheaf.stalk x) (stalk M x),
        ∀ i, b i = germ M hx (v i) := by
  constructor
  · intro h
    exact ⟨Module.Basis.mk h.1 h.2.ge,fun i ↦ Module.Basis.mk_apply _ _ _⟩
  · rintro ⟨b,hb⟩
    rw [AtFrame,← show ⇑b = (fun i ↦ germ M hx (v i)) from funext hb]
    exact ⟨b.linearIndependent,b.span_eq⟩

theorem atFrame_res (v : I → sec M U) (k : D ≤ U) (hd : x ∈ D) :
    AtFrame (fun i ↦ resM k (v i)) hd ↔ AtFrame v (k hd) := by
  simp only [AtFrame,germ_res]

theorem atFrame_of_data (p : FrameGerms.Data M U I) (hu : x ∈ U) : AtFrame p.v hu :=
  (atFrame_basis _ _).mpr ⟨p.atPoint x hu,p.agree x hu⟩

theorem combined_iff (h : C.ShortExact) (v : I → sec C.X₁ U)
    (q : FrameGerms.Data C.X₃ V K) (k : D ≤ V) (b : K → sec C.X₂ D)
    (hb : ∀ i, C.g.val.app (op D) (b i) = resM k (q.v i)) (hx : x ∈ U ⊓ D) :
    AtFrame (combined C.f v b) hx ↔ AtFrame v hx.1 := by
  obtain ⟨hi,he,_⟩ := (TensorStalk.shortExact_iff _).mp h x
  let a := fun i ↦ germ C.X₁ hx.1 (v i)
  let w := fun j ↦ germ C.X₂ hx.2 (b j)
  have eq : pointMap x C.g ∘ w = ⇑(q.atPoint x (k hx.2)) :=
    (germ_lift q.v k b hb hx.2).trans (vector_eq q _)
  have hw : LinearIndependent (X.presheaf.stalk x) (pointMap x C.g ∘ w) := by
    rw [eq]
    exact (q.atPoint x _).linearIndependent
  have hs : Submodule.span (X.presheaf.stalk x) (Set.range (pointMap x C.g ∘ w)) = ⊤ := by
    rw [eq]
    exact (q.atPoint x _).span_eq
  rw [AtFrame,germ_combined]
  exact ⟨fun hv ↦ ⟨Algebra.recover_independent _ a w hv.1,Algebra.recover_span _ _ a w hi he hw hv.2⟩,
    fun hv ↦ ⟨Algebra.independent _ _ a w hi he hv.1 hv.2 hw,Algebra.span _ _ a w he hv.2 hs⟩⟩

theorem persist [Fintype I] (h : FiniteLocallyFree M) (v : I → sec M U)
    (hx : x ∈ U) (hv : AtFrame v hx) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ ∀ (y : X) (hy : y ∈ D), AtFrame v (k hy) := by
  obtain ⟨b,hb⟩ := (atFrame_basis v hx).mp hv
  obtain ⟨D,k,hd,p,hp⟩ := HomGerm.frame_near h v hx b hb
  refine ⟨D,k,hd,fun y hy ↦ (atFrame_res v k hy).mp ?_⟩
  rw [← show p.v = (fun i ↦ resM k (v i)) from funext hp]
  exact atFrame_of_data p hy

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
