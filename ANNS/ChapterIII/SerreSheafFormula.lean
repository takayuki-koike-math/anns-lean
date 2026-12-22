module

public import ANNS.ChapterIII.SerreSheafDuality

/-! # ANNS III.2.121. Integration formula for the induced isomorphism on sheaf cohomology -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M N : Coefficients A} (b : A.Pure n)
variable {E : Object A r} (e : M ≅ E.sheaf)

variable [T2Space X] [CompactSpace X]
variable {b} (g : Fundamental.Metric b)
open Partners

def integral (u : E.data.Form ⊤ 0 q) (w : (Dual.bundle E.data).data.Form ⊤ n l) : ℂ :=
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  (evaluation E.data).integrate g w u

theorem induced_class (hq : q+l = n) (u : cycles (E.data.dbar ⊤ 0) q)
    (w : cycles ((Dual.bundle E.data).data.dbar ⊤ n) l) :
    induced e g hq
      (ordinary b e q (classOf _ (fun _ z ↦ E.data.dbar_square z) q u))
      (twisted b e l (classOf _ (fun _ z ↦ (Dual.bundle E.data).data.dbar_square z) l w)) =
      integral (E := E) g u.val w.val := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  change (evaluation E.data).dolIso g (Nat.zero_add n) hq
    ((ordinary b e q).symm (ordinary b e q _)) ((twisted b e l).symm (twisted b e l _)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

def forRank (b : A.Pure n) (h : Modules.Rank M r) (q : ℕ) (hq : q ≤ n) :
    Group A M q ≃L[ℂ] StrongDual ℂ (Group A (twist b M) (n-q)) :=
  induced (E := Gluing.ofModule (A := A) h) (Gluing.sectionIso (A := A) h)
    (Tangent.Hermitian.choose b) (Nat.add_sub_of_le hq)

theorem lemma_2_121_ii_rank (b : A.Pure n) (h : Modules.Rank M r) (q : ℕ) (hq : q ≤ n) :
    Nonempty (Group A M q ≃L[ℂ] StrongDual ℂ (Group A (twist b M) (n-q))) :=
  ⟨forRank b h q hq⟩

end Serre

end ANNS.ChapterIII.ComplexGeometry
