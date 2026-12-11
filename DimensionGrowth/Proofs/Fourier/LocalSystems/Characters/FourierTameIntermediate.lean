/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualMarkedNormalization
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOnePullbackRamification

/-! Codimension-one tameness of an intermediate finite étale cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.FundamentalGroup IsLocalRing
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

/-- Any finite étale domination by a tame cover gives tameness for the
intermediate cover. For each field factor below, lift its point and apply
Stacks 0EXV to the tower of finite separable residue-field extensions. -/
theorem tameInCodimensionOne_of_finiteEtaleDomination {X U Y T : Scheme.{0}}
    (j : U ⟶ X) (f : T ⟶ U) (g : Y ⟶ T) [IsFinite g] [Etale g] [Surjective g]
    (tame : IsTamelyRamifiedInCodimensionOne j (g ≫ f)) : IsTamelyRamifiedInCodimensionOne j f := by
  intro Z hZ hD hV K L _ _ _ _ _ _ _ _ _ hFF
  obtain ⟨w,v,hw,hv,e,he⟩ := hFF
  obtain ⟨y,hy⟩ := g.surjective (v (closedPoint L))
  let O := X.presheaf.stalk Z.genericPoint
  let F := T.residueField (g y)
  let M := Y.residueField y
  let a : F ≅ CommRingCat.of L := T.residueFieldCongr hy ≪≫ e.toCommRingCatIso
  have aSpec : Spec.map a.hom ≫ T.fromSpecResidueField (g y) = v := by
    change Spec.map ((T.residueFieldCongr hy).hom ≫ CommRingCat.ofHom e.toRingHom) ≫ _ = _
    rw [Spec.map_comp,Category.assoc,Scheme.residueFieldCongr_fromSpecResidueField,he]
  let : Algebra L F := a.inv.hom.toAlgebra
  have surj : Function.Surjective (algebraMap L F) := a.symm.commRingCatIsoToRingEquiv.surjective
  have : Module.Finite L F := Module.Finite.of_surjective (Algebra.linearMap L F) surj
  have : Algebra.IsSeparable L F := ⟨fun z ↦ by obtain ⟨u,rfl⟩ := surj z; exact isSeparable_algebraMap u⟩
  let : Algebra F M := (g.residueFieldMap y).hom.toAlgebra
  have : Module.Finite F M := residueField_finite_of_locallyQuasiFinite g y
  have : Algebra.IsSeparable F M :=
    inferInstanceAs (letI := (g.residueFieldMap y).hom.toAlgebra; Algebra.IsSeparable (T.residueField (g y)) (Y.residueField y))
  let : Algebra L M := ((g.residueFieldMap y).hom.comp a.inv.hom).toAlgebra
  have : IsScalarTower L F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite L M := Module.Finite.trans F M
  have : Algebra.IsSeparable L M := Algebra.IsSeparable.trans L F M
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra O M := ((algebraMap L M).comp (algebraMap O L)).toAlgebra
  have : IsScalarTower O L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O K M := IsScalarTower.of_algebraMap_eq fun z ↦
    congrArg (algebraMap L M) (IsScalarTower.algebraMap_apply O K L z)
  have : Module.Finite K M := Module.Finite.trans L M
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.trans K L M
  apply IsDiscreteValuationRing.isTamelyRamified_of_isTamelyRamified_tower O K L M
  apply tame Z hZ hD hV K M
  refine ⟨w,Y.fromSpecResidueField y,hw,?_,?_⟩
  · have q : Y.fromSpecResidueField y ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L M)) ≫ v := by
      change _ = Spec.map (a.inv ≫ g.residueFieldMap y) ≫ _
      rw [Spec.map_comp,Category.assoc,←aSpec,←Category.assoc (Spec.map a.inv),←Spec.map_comp,
        Iso.hom_inv_id,Spec.map_id,Category.id_comp,Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [←Category.assoc,q,Category.assoc,hv,←Spec.map_comp_assoc]
    rfl
  · refine ⟨(Y.residueFieldCongr (Scheme.fromSpecResidueField_apply y (closedPoint M))).commRingCatIsoToRingEquiv,?_⟩
    exact Scheme.residueFieldCongr_fromSpecResidueField (Scheme.fromSpecResidueField_apply y (closedPoint M))

end DimensionGrowth.Fourier
