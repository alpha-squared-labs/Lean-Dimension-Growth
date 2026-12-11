/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldStalkInvariants
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleConstantSectionsPullback

/-! Descent of a one-dimensional binary module from the geometric point of a field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleField EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- An injective map between binary lines is invertible. -/
theorem fourierBinaryLine_isoOfMono {A B : M} (f : A ⟶ B) [Mono f] (a : A ≅ N) (b : B ≅ N) :
    IsIso f := by
  have : Finite A := Finite.of_equiv (ZMod 2) a.symm.toLinearEquiv.toEquiv
  have inj := (ModuleCat.mono_iff_injective f).mp (inferInstance : Mono f)
  exact (ConcreteCategory.isIso_iff_bijective f).mpr ⟨inj,
    (Finite.injective_iff_surjective_of_equiv (a ≪≫ b.symm).toLinearEquiv.toEquiv).mp inj⟩

/-- A binary sheaf with one-dimensional geometric stalk over an arbitrary
field is the constant line. The stalk is taken at its separable closure. -/
def fourierBinaryFieldLine (k : Type) [Field k] (F : Sheaf (Spec (.of k)).smallEtaleTopology M)
    (rank : (Scheme.pointSmallEtale (Spec.algebraMap k (SeparableClosure k))).sheafFiber.obj F ≅ N) :
    F ≅ (constantSheaf (Spec (.of k)).smallEtaleTopology M).obj N := by
  let S := Spec (.of k)
  let s := Spec.algebraMap k (SeparableClosure k)
  let Φ := Scheme.pointSmallEtale s
  let a := rank.inv 1
  have fixed (g : Gal(SeparableClosure k/k)) :
      ((AffineEtaleStalk.pointMap (RingHom.id k) g).sheafFiber (A := M)).app F a = a := by
    let ρ := AffineEtaleStalk.stalkAction (Ω := SeparableClosure k) (RingHom.id k) F
    have left (x : (Φ.sheafFiber (A := M)).obj F) : ρ g⁻¹ (ρ g x) = x := by
      change (ρ g⁻¹ * ρ g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have inj : Function.Injective (ρ g) := Function.LeftInverse.injective left
    have an : a ≠ 0 := rank.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero
    have bn : ρ g a ≠ 0 := fun h ↦ an (inj (h.trans (map_zero _).symm))
    change ρ g a = a
    apply rank.toLinearEquiv.injective
    exact (show ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y by decide) _ _
      (rank.toLinearEquiv.map_ne_zero_iff.mpr bn) (rank.toLinearEquiv.map_ne_zero_iff.mpr an)
  have desc := ((fieldGlobalGerm_fixed_iff k F a).mp fixed).exists
  let u := desc.choose
  have hu : fieldGlobalGerm k F u = a := desc.choose_spec
  let v := (sectionsConstantHom (R := ZMod 2) S).hom.app F (ULift.up u)
  have eval : ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (N))).app (op (baseObject S)) ≫
      v.hom.app (op (baseObject S))) (1 : ZMod 2) = u :=
    (sectionsConstantHom_inv_apply F v).symm.trans
      (congrArg ULift.down (((sectionsConstantHom (R := ZMod 2) S).app F).addCommGroupIsoToAddEquiv.symm_apply_apply (ULift.up u)))
  let P := Φ.sheafFiber (A := M)
  let left := Φ.sheafFiberConstantSheafIso (N)
  have nz : P.map v ≠ 0 := by
    intro z
    have natural := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality v.hom (baseObject S) (fieldBasePoint k))
      ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (N))).app (op (baseObject S)) (1 : ZMod 2))
    have ha : fieldGlobalGerm k F u = 0 := by
      change Φ.toPresheafFiber (baseObject S) (fieldBasePoint k) F.obj u = 0
      rw [← eval]
      exact natural.symm.trans (by change P.map v _ = 0; rw [z]; rfl)
    exact (rank.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero) (hu.symm.trans ha)
  have : IsSimpleModule (ZMod 2) (P.obj ((constantSheaf S.smallEtaleTopology M).obj N)) :=
    IsSimpleModule.congr left.toLinearEquiv
  have : Mono (P.map v) := (ModuleCat.mono_iff_injective _).mpr
    ((P.map v).hom.injective_of_ne_zero (fun h ↦ nz (ModuleCat.hom_ext h)))
  have localIso := fourierBinaryLine_isoOfMono (P.map v) left rank
  have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ s) (by
    ext x
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨(),default,Subsingleton.elim _ _⟩)
  have : IsIso v := ((pts.jointlyReflectIsomorphisms M).isIso_iff v).mpr (by
    rintro ⟨_,⟨_⟩⟩
    exact localIso)
  exact (asIso v).symm

end DimensionGrowth
