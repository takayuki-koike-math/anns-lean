module

public import ANNS.ChapterIII.BundleProjected
public import ANNS.ChapterII.BundleSheafLocal
public import ANNS.ChapterII.GeometricDescentCharts

/-! # ANNS III.2.11–12. The module sheaf of holomorphic sections -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

def predicate : BundleSections.Regular A.functions V where
  good := P.Good
  zero x := by
    obtain ⟨i,hi⟩ := P.cover x
    apply (P.good_iff (i := i) hi).mpr
    exact (good_const (0 : H r)).congr (Eventually.of_forall fun _ ↦ (map_zero _).symm)
  add := by
    intro f g x hf hg
    obtain ⟨i,hi⟩ := P.cover x
    rw [P.good_iff (i := i) hi] at hf hg ⊢
    exact (hf.add hg).congr (Eventually.of_forall fun _ ↦ (map_add _ _ _).symm)
  smul := by
    intro a f x ha hf
    obtain ⟨i,hi⟩ := P.cover x
    rw [P.good_iff (i := i) hi] at hf ⊢
    exact ((show A.Good a x from ha).smul hf).congr
      (Eventually.of_forall fun _ ↦ (map_smul _ _ _).symm)

theorem locality : BundleSections.Local P.predicate := by
  intro f g x hf he
  apply Atlas.RegularAt.congr (show P.Good f x from hf)
  filter_upwards [he] with z hz
  exact congrArg (fun t : V z ↦ (⟨z,t⟩ : TotalSpace (H r) V)) hz

abbrev sheaf : Modules.Mod (ANNS.ChapterII.Ringed.InternalHom.space A.functions) := P.predicate.sheaf

def basis (i : P.I) : BasisChart P.predicate (P.U i) (Fin r) where
  read := P.read i
  write := P.write i
  left _ hx := P.write_read hx
  right _ hx := P.read_write hx
  good _ _ hx hf := good_pi.mp ((P.good_iff hx).mp hf)
  constant v _ hx := P.good_write hx (good_const v)

theorem framed : Framed P.predicate := by
  intro x
  obtain ⟨i,hi⟩ := P.cover x
  exact ⟨P.U i,hi,Fin r,inferInstance,⟨P.basis i⟩⟩

def frames : Frames P.sheaf r where
  I := P.I
  U := P.U
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (show ∃ i, x ∈ P.U i from P.cover x))
  e i := Triv.reindex (P.basis i).chart (Equiv.refl _)

theorem locally_free : Modules.Rank P.sheaf r := P.frames.rank

theorem finite_locally_free : Modules.FiniteLocallyFree P.sheaf := P.framed.finite

theorem expansion {T : Opens X} {i : P.I} (h : T ≤ P.U i) (s : sec P.sheaf T) :
    ∑ j, (P.basis i).readMap h s j • (P.basis i).basis h j = s :=
  (P.basis i).expansion h s

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
