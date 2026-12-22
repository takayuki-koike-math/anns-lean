module

public import ANNS.ChapterIII.PanelTransforms
public import ANNS.ChapterIII.GlobalEquationPull

/-! # ANNS III.2.73. Reading a global equation and its point order in any full plane chart. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Along
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable (a : Panel M)

abbrev Sec (M : Atlas X) := Sections M.object.space ⊤

def value (M : Atlas X) (p : X) : Sec M →+* ℂ :=
  (M.object.germValue p).comp (globalGerm M.object p)

theorem value_ext {s t : Sec M} (h : ∀ p, value M p s = value M p t) : s = t := by
  change (show M.Ring ⊤ from s) = (show M.Ring ⊤ from t)
  apply Subtype.ext
  funext p
  exact (Atlas.value (A := M) (W := ⊤) s p).symm.trans
    ((h p.val).trans (Atlas.value (A := M) (W := ⊤) t p))

theorem pull_value (φ : N.object ⟶ M.object) (t : Sec M) (y : Y) :
    value N y (LocalCoordinates.pull φ t) = value M (φ.val.base y) t :=
  value_pull φ y t

theorem pull_regular (φ : N.object ⟶ M.object) (h : Full φ) {s : Sec M} (hs : Regular M.object s) :
    Regular N.object (LocalCoordinates.pull φ s) := by
  intro q
  change globalGerm N.object q.val _ ∈ _
  rw [← local_global]
  exact h q.val (hs ⟨_,trivial⟩)

theorem order_in_chart (t : Sec M) {s : Sec Node.A}
    (he : ∀ z : H 2, value M (a.loc z) t = value Node.A z s) :
    pointOrder (globalGerm M.object a.origin t) =
      pointOrder (globalGerm Node.A.object (0 : H 2) s) := by
  have h : LocalCoordinates.pull a.incl t = s :=
    value_ext (M := Node.A) fun z ↦ (pull_value (N := Node.A) (M := M) a.incl t z).trans (he z)
  rw [← h,← local_global]
  exact (pointOrder_equiv (openStalk a.incl (0 : H 2)) _).symm

variable [T2Space X] [SecondCountableTopology X]

abbrev pulled (t : Sec M) : Sec a.up := LocalCoordinates.pull a.down t

theorem pulled_regular {t : Sec M} (ht : Regular M.object t) :
    Regular a.up.object (a.pulled t) :=
  pull_regular (N := a.up) (M := M) a.down (a.modification.full a.smooth) ht

theorem pulled_divisor {t : Sec M} (ht : Regular M.object t) :
    a.totalMap (Principal.divisor M.manifold (liftUnit ht)) =
      Principal.divisor a.smooth (liftUnit (a.pulled_regular ht)) := by
  apply transform_global _ _ _ ht (a.pulled_regular ht)
  apply value_ext (M := a.up)
  intro p
  change a.up.object.germValue p (germAt a.up.object (U := ⊤)
    (show p ∈ (⊤ : Opens a.up.object.space) from trivial) _) = _
  rw [germ_read]
  exact (congrArg (a.up.object.germValue p) (local_global a.down p t)).trans rfl

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
