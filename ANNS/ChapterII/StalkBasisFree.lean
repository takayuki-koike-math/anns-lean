module

public import ANNS.ChapterII.StalkBasisDual

/-! # ANNS II.3.103–105. A basis of the stalk from a local basis of any cardinality. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkBasis

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}
open TensorStalk
open Twist SheafOfModules
open scoped Classical
variable {I : Type u} (e : M.over U ≅ localFree U I) (hx : x ∈ U)

theorem generator_germ (h : T ≤ U) (ht : x ∈ T) (i : I) :
    germ M ht (generator e h i) = vector e hx i :=
  (congrArg (germ M ht) (generator_res e le_rfl h i)).trans (germ_res h _ ht)

theorem finite_expansion (z : stalk M x) :
    ∃ s : Finset I, z = ∑ i ∈ s, coordinate e hx i z • vector e hx i := by
  obtain ⟨T,h,ht,a,rfl⟩ := rep hx z
  obtain ⟨D,k,hd,s,hs⟩ := trim_near e h x ht a
  have he := hs s le_rfl
  rw [trim_sum] at he
  refine ⟨s,?_⟩
  rw [← germ_res k a hd]
  refine (congrArg (germ M hd) he.symm).trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [germ_smul,generator_germ e hx]
  exact congrArg (· • vector e hx i) (value_germ e hx (k.trans h) hd i _).symm

theorem spans : ⊤ ≤ Submodule.span (X.presheaf.stalk x) (Set.range (vector e hx)) := by
  intro z _
  obtain ⟨s,hs⟩ := finite_expansion e hx z
  rw [hs]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def basis (hx : x ∈ U) : Module.Basis I (X.presheaf.stalk x) (stalk M x) :=
  Module.Basis.mk (independent e hx) (spans e hx)

theorem basis_apply (i : I) : basis e hx i = vector e hx i :=
  Module.Basis.mk_apply _ _ _

theorem basis_coord (i : I) : (basis e hx).coord i = coordinate e hx i := by
  apply (basis e hx).ext
  intro j
  rw [Module.Basis.coord_apply,Module.Basis.repr_self,basis_apply,coordinate_vector]
  simp [Finsupp.single_apply]

theorem repr_germ (h : T ≤ U) (ht : x ∈ T) (a : sec M T) (i : I) :
    (basis e hx).repr (germ M ht a) i = germR ht (readAt e h i a) := by
  rw [← Module.Basis.coord_apply,basis_coord]
  exact value_germ e hx h ht i a

theorem locally_free (hm : Modules.LocallyFree M) (x : X) :
    Module.Free (X.presheaf.stalk x) (stalk M x) := by
  obtain ⟨q,hq⟩ := hm
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  exact Module.Free.of_basis (basis (localBasis q i) hi)

/-- The stalkwise argument immediately preceding Definition II.3.105. -/
theorem flat (hm : Modules.LocallyFree M) : Modules.Flat M := by
  apply (TensorStalk.flat_iff _).mpr
  intro y
  have := locally_free hm y
  infer_instance

end ANNS.ChapterII.Ringed.StalkBasis
