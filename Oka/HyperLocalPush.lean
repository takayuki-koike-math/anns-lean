module

public import Oka.HyperLocalTransfer
public import Oka.HyperBoundedPush
public import Oka.GrauertProperCover

/-! Local amplitude of a proper derived direct image at one fibre and near arbitrary compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (coh K i))

include a b m p t

theorem upper_near_fibre {y : Y} {u : ℤ} {r : ℕ} {D : Opens X}
    (j : ∀ x, f x = y → x ∈ D) (h : upperOn K u D)
    (l : ∀ x, f x = y → a.relativeDim b (σ := σ) x ≤ r) :
    ∃ V : Opens Y, y ∈ V ∧ upperOn ((direct σ).rightDerivedFunctorPlus.obj K) (u+r) V := by
  obtain ⟨P,v,k⟩ := a.grauert_near b m p l
  obtain ⟨Q,w,i⟩ := Grauert.neighbourhood (p := y) p (D := D) (fun x => j x.val x.property)
  refine ⟨Q ⊓ P,⟨w,v⟩,local_upper K ?_ ?_⟩
  · exact fun n e => ZeroOn.mono (h n e) ((pre_le f inf_le_left).trans i)
  · exact fun i _ q e => ZeroOn.mono (k (t i) q e) inf_le_right

theorem upper_near_compact (h : locallyBounded R K) {E : Set Y} (e : IsCompact E) :
    ∃ (V : Opens Y) (u : ℤ) (r : ℕ), E ⊆ V ∧ upperOn K u (pre f V) ∧
      upperOn ((direct σ).rightDerivedFunctorPlus.obj K) (u+r) V := by
  obtain ⟨P,r,v,k⟩ := a.compact_bound b m p e
  obtain ⟨Q,w,u,i⟩ := near_preimage K p h e
  have z : upperOn K u (pre f (Q ⊓ P)) :=
    fun n d => ZeroOn.mono (i n d) (pre_le f inf_le_left)
  exact ⟨Q ⊓ P,u,r,fun _ x => ⟨w x,v x⟩,z,local_upper K z
    (fun j _ q d => ZeroOn.mono (k (t j) q d.le) inf_le_right)⟩

theorem local_push (h : locallyBounded R K) :
    locallyBounded S ((direct σ).rightDerivedFunctorPlus.obj K) := by
  intro y
  obtain ⟨V,u,r,i,_,k⟩ := a.upper_near_compact b m K p t h (isCompact_singleton (x := y))
  exact ⟨V,i (mem_singleton y),u+r,k⟩
end Oka.Grauert.Ringed.IsComplexSpace
