/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGeometricConstants
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitGeometricGalois
import Mathlib.RingTheory.Ideal.GoingUp

/-! The absolute Galois groups at the points of the geometric generic
fibre of the parameter trait in SGA 7 I, Exp. I, 4.2(ii)(a). -/

@[expose] public noncomputable section
open IsLocalRing DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem right_integral (K E C : Type) [Field K] [Field E] [Field C]
    [Algebra K E] [Algebra K C] [Algebra.IsIntegral K C] :
    (Algebra.TensorProduct.includeRight (R := K) (A := C) (B := E)).toRingHom.IsIntegral := by
  let := Algebra.TensorProduct.rightAlgebra (R := K) (A := C) (B := E)
  exact algebraMap_isIntegral_iff.mpr
    ((Algebra.TensorProduct.commRight K E C).isIntegral_iff.mp inferInstance)

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (k : ℕ)
local notation "G" => geometricParameterRing R k
local notation "K" => FractionRing R
local notation "E" => FractionRing G
local notation "C" => AlgebraicClosure K
local notation "D" => parameterConstantExtension R k

/-- Every prime of the constant extension of the parameter generic field is maximal. -/
theorem parameterConstantExtension_isMaximal (Q : Ideal D) [Q.IsPrime] : Q.IsMaximal := by
  let f := (Algebra.TensorProduct.includeRight (R := K) (A := C) (B := E)).toRingHom
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap f (right_integral K E C) Q
  have eq : Q.comap f = ⊥ := Ideal.eq_bot_of_prime _
  rw [eq]
  infer_instance

/-- Wildness of every field quotient, including the geometric generic
field itself when the original trait is strictly henselian. -/
theorem parameterConstantExtension_quotientGalois (W : Type) [Field W] (f : D →+* W)
    (surj : Function.Surjective f) (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    (U : OpenNormalSubgroup (Gal(SeparableClosure W/W))) :
    IsPGroup p (Gal(SeparableClosure W/W) ⧸ U.toSubgroup) := by
  let i := (Algebra.TensorProduct.includeRight (R := K) (A := C) (B := E)).toRingHom
  let j := (Algebra.TensorProduct.includeLeft (S := K) (R := K) (A := C) (B := E)).toRingHom
  let : Algebra E W := (f.comp i).toAlgebra
  let : Algebra C W := (f.comp j).toAlgebra
  have : Algebra.IsIntegral E W := algebraMap_isIntegral_iff.mp
    (RingHom.IsIntegral.trans i f (right_integral K E C) (f.isIntegral_of_surjective surj))
  let g := ((geometricParameterResidueEquiv R k).symm.toRingHom.comp
    (algebraMap (ResidueField (parameterLocalRing R k)) _)).comp
    ((parameterResidueEquiv R k).symm.toRingHom.comp
      (algebraMap (ResidueField R) (FractionRing (MvPolynomial (Fin k) (ResidueField R)))))
  have : CharP (ResidueField G) p := charP_of_injective_ringHom g.injective p
  have : IsSepClosed (ResidueField G) := geometricGerm_residue_isSepClosed _
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨_,_,irr⟩ := geometricParameter_uniformizer R k hπ
  apply strictTrait_geometricAbsoluteGalois irr.ne_zero irr.not_isUnit
    (show algebraMap E W (algebraMap G E _) ∈ Set.range (algebraMap C W) from ?_) p U
  refine ⟨algebraMap K C (algebraMap R K π),?_⟩
  change f (j (algebraMap K C (algebraMap R K π))) = f (i _)
  rw [← parameterGeneric_constant]
  exact congrArg f ((Algebra.TensorProduct.includeLeft (S := K) (R := K) (A := C) (B := E)).commutes _ |>.trans
    ((Algebra.TensorProduct.includeRight (R := K) (A := C) (B := E)).commutes _).symm)

/-- Over every point of the constant extension the absolute Galois group
has only p-groups as its finite continuous quotients. -/
theorem parameterConstantExtension_absoluteGalois (Q : Ideal D) [Q.IsPrime]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    (U : OpenNormalSubgroup (Gal(SeparableClosure Q.ResidueField/Q.ResidueField))) :
    IsPGroup p (Gal(SeparableClosure Q.ResidueField/Q.ResidueField) ⧸ U.toSubgroup) := by
  have : Q.IsMaximal := parameterConstantExtension_isMaximal R k Q
  exact parameterConstantExtension_quotientGalois R k Q.ResidueField (algebraMap D Q.ResidueField)
    Q.algebraMap_residueField_surjective p U

end DimensionGrowth.EtaleNearbyCycles
