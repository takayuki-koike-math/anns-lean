module

public import ANNS.ChapterIII.TensorSheafSwap
public import ANNS.ChapterII.TensorStalkLocal
public import ANNS.ChapterII.TensorStalkRepresentatives
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS III.2.135. Local induction on sections of a sheaf tensor product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace DefiningIdeal

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


open TensorStalk Twist.LocalCoordinates

theorem local_induction (P : ∀ V : Opens S, sec ((Modules.tensor N).obj M) V → Prop)
    (ha : ∀ V a b,P V a → P V b → P V (a+b))
    (hp : ∀ V (a : sec M V) (b : sec N V),P V (pureTensor a b))
    (hr : ∀ {V W} (i : W ≤ V) (a), P V a → P W (resM i a))
    (t : sec ((Modules.tensor N).obj M) U) {x : S} (hx : x ∈ U) :
    ∃ (W : Opens S) (i : W ≤ U),x ∈ W ∧ P W (resM i t) := by
  obtain ⟨V,k,hy,w,hw⟩ := pre_representative (A := raw M N) (germ _ hx t) hx
  change sec M V ⊗[R S V] sec N V at w
  change germ ((Modules.tensor N).obj M) hy (toTensor M N V w) = germ _ hx t at hw
  obtain ⟨W,hz,i,j,he⟩ := equal_after hy hx _ _ hw
  refine ⟨W,j,hz,?_⟩
  rw [← he]
  apply hr i
  clear hw he
  induction w using TensorProduct.inductionOn with
  | tmul a b => exact hp V a b
  | add a b h k => rw [map_add]; exact ha _ _ _ h k

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
