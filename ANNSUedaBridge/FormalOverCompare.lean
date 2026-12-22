module

public import ANNSUedaBridge.FormalOverFrame

/-! # ANNS IV.6.1–4 and IV.6.15. Comparing two modules using a compatible system of local units -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed Modules Descent Descent.Frame
namespace FormalPrinciple.Compare
universe u
variable {B : RingedSpace.{u}} {M N : Modules.Mod B}
  {ι : Type u} {P : ι → Opens B} {D T S : Opens B}

variable {V W : ι → Opens B} (e : ∀ i, Frame M (V i)) (d : ∀ i,P i ≤ V i)
  (f : ∀ i, Frame N (W i)) (b : ∀ i,P i ≤ W i)
  (u : ∀ i {T : Opens B}, T ≤ P i → (R B T)ˣ)
  (r : ∀ i {D T : Opens B} (h : T ≤ P i) (k : D ≤ T),
    resR k (u i h).val = (u i (k.trans h)).val)
  (c : ∀ i j {T : Opens B} (h : T ≤ P i) (k : T ≤ P j),
    coeff (e i) (e j) (h.trans (d i)) (k.trans (d j)) * (u j k).val =
      (u i h).val * coeff (f i) (f j) (h.trans (b i)) (k.trans (b j)))

def coord (i : ι) (h : T ≤ P i) : sec N T ≃ₗ[R B T] sec M T :=
  (Framing.coord (f i) (h.trans (b i))).trans
    ((LinearEquiv.smulOfUnit (u i h)).trans (Framing.coord (e i) (h.trans (d i))).symm)

theorem coord_apply (i : ι) (h : T ≤ P i) (a : sec N T) :
    coord e d f b u i h a = vec (e i) (h.trans (d i))
      ((u i h).val * val (f i) (h.trans (b i)) a) := rfl

include r c in
def maps : LocalMap N M P where
  map i _ h := (coord e d f b u i h).toLinearMap
  natural := by
    intro i D T h k a
    change resM k (coord e d f b u i h a) = coord e d f b u i (k.trans h) (resM k a)
    rw [coord_apply,coord_apply,← vec_res,map_mul,r i h k,val_res]
  agree := by
    intro i j T h k a
    apply (Framing.coord (e i) (h.trans (d i))).injective
    change val (e i) _ (coord e d f b u i h a) = val (e i) _ (coord e d f b u j k a)
    rw [Framing.val_change (e i) (e j) (h.trans (d i)) (k.trans (d j)) (coord e d f b u j k a),
      coord_apply,coord_apply,val_vec,val_vec,
      Framing.val_change (f i) (f j) (h.trans (b i)) (k.trans (b j)) a,
      ← mul_assoc,← mul_assoc,c i j h k]

def iso (h : S ≤ iSup P) : N.over S ≅ M.over S :=
  OverMap.iso (maps e d f b u r c) h (fun i _ k => (coord e d f b u i k).bijective)

end FormalPrinciple.Compare
end
end ANNS.ChapterIV.JetTopology
