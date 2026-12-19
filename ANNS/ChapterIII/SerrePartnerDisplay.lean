module

public import ANNS.ChapterIII.SerrePartnerFrame
public import ANNS.ChapterIII.DisplayCocycle

/-! # ANNS III.2.121. Dual displays have inverse transpose transition matrices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

theorem flip_read (F : P.Frame U) (hx : x ∈ U) (v : V x) :
    (B.flip.frame (B.frame F)).read x v = F.read x v := by
  funext i
  rw [B.flip.frame_read _ hx]
  exact B.frame_write F hx i v

theorem flip_frame (F : P.Frame U) : B.flip.frame (B.frame F) = F := by
  let G := B.flip.frame (B.frame F)
  have e : G.basis = F.basis := by
    funext y
    apply DFunLike.ext
    intro i
    rw [← G.column y.property,← F.column y.property]
    have h := B.flip_read F y.property (G.write y.val (Pi.single i 1))
    change G.read _ _ = _ at h
    rw [G.read_write y.property] at h
    exact (F.write_read y.property _).symm.trans (congrArg (F.write y.val) h.symm)
  exact (show ∀ H J : P.Frame U, H.basis = J.basis → H = J from by
    rintro ⟨H,h⟩ ⟨J,j⟩ e
    cases e
    rfl) G F e

abbrev display (a : P.Display) : Q.Display :=
  ⟨a.chart,a.admitted,a.T,B.frame a.frame,a.base,a.source,a.valid⟩

abbrev inside (a : P.Inside U) : Q.Inside U := ⟨B.display a.val,a.property⟩

theorem flip_display (a : P.Display) : B.flip.display (B.display a) = a := by
  simp only [display,flip_frame]

theorem dual_change (a b : P.Display) (ha : x ∈ a.base) (hb : x ∈ b.base) (i j : Fin r) :
    (B.display a).coefficient (B.display b) i j x = b.coefficient a j i x := by
  change (B.frame a.frame).read x ((B.frame b.frame).write x (Pi.single j 1)) i = _
  rw [B.frame_read _ (a.valid ha),B.frame_write _ (b.valid hb)]
  rfl

theorem cancel_change (a b : P.Display) (ha : x ∈ a.base) (hb : x ∈ b.base) (i j : Fin r) :
    ∑ k, (B.display a).coefficient (B.display b) k i x * a.coefficient b k j x =
      if i = j then 1 else 0 := by
  simp only [B.dual_change a b ha hb,← b.coefficient_comp a b ha]
  rw [Display.coefficient,b.frame.read_write (b.valid hb),Pi.single_apply]

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
