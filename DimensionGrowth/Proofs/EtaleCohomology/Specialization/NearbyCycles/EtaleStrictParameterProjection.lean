/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import StacksFrontier.RingTheory.Etale.IndEtaleTensorProduct

/-! On affine charts of SGA 7 I, Exposé I, 4.2(ii), the original strict
local ring is ind-étale over the chart pulled back to the strict local
ring of the parameter space. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (B : BigEtaleSite.{0}) {R : Type} [CommRing R]
local notation "X" => Spec (CommRingCat.of R)
variable (hR : B.Contains (Spec (CommRingCat.of R))) (x : GeometricPoint (Spec (CommRingCat.of R)))
local notation "x₀" => x.hom (closedPoint x.residueField)
local notation "A" => ↥(etaleLocalRing B (X) hR x)

/-- Affine coordinates map canonically into the strict local ring of
the chosen geometric point, through its ordinary local ring. -/
def affineStrictGerm : R →+* A :=
  (structureSheafStalkFromLocalRing B (X) hR x).comp
    (StructureSheaf.toStalk R x₀).hom

/-- These affine coordinates induce the structure map of the strict
localization used in the nearby-cycle fibre. -/
theorem spec_affineStrictGerm :
    Spec.map (CommRingCat.ofHom (affineStrictGerm B hR x)) =
      strictHenselizationToBase B (Spec (.of R)) hR x := by
  rw [strictHenselizationToBase, Spec.fromSpecStalk_eq']
  exact Spec.map_comp _ _

/-- The actual étale local ring of a point of Spec R is ind-étale over R. -/
theorem affineStrictGerm_indEtale :
    letI := (affineStrictGerm B hR x).toAlgebra
    StacksDraft.IndEtale R (A) := by
  let := (affineStrictGerm B hR x).toAlgebra
  let Rₓ := ↥((X).presheaf.stalk x₀)
  let : Algebra R Rₓ := (StructureSheaf.toStalk R x₀).hom.toAlgebra
  have : IsScalarTower R Rₓ (A) := IsScalarTower.of_algebraMap_eq' (R := R) (S := Rₓ) («A» := (A)) rfl
  have : IsLocalization.AtPrime Rₓ (x₀).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (x₀)
  exact StacksDraft.indEtale_comp (StacksDraft.indEtale_atPrime (x₀).asIdeal) (indEtale_etaleLocalRing B (X) hR x)

variable {P : Type} [CommRing P] [Algebra P R] (hP : B.Contains (Spec (.of P)))
local notation "f" => Spec.algebraMap P R
local notation "s" => x.map (f)
local notation "D" => ↥(etaleLocalRing B (Spec (.of P)) hP (s))
local instance : Algebra P (D) := (affineStrictGerm B hP (s)).toAlgebra
local instance : Algebra R (A) := (affineStrictGerm B hR x).toAlgebra
local instance : Algebra P (A) := ((affineStrictGerm B hR x).comp (algebraMap P R)).toAlgebra
local instance : IsScalarTower P R (A) := IsScalarTower.of_algebraMap_eq' (R := P) (S := R) («A» := (A)) rfl

/-- The map of strict local rings induced by the projection respects the
original parameter coordinates. -/
def affineStrictProjection : (D) →ₐ[P] (A) where
  __ := etaleLocalRingHom B hR hP (f) x
  commutes' t := by
    have comp := etaleLocalRingHom_comp_fromLocalRing B hR hP (f) x
    have ht := DFunLike.congr_fun comp ((StructureSheaf.toStalk P
      ((s).hom (closedPoint (s).residueField))).hom t)
    have natural := congrArg (fun h ↦ h.hom t)
      (stalkMap_toStalk (CommRingCat.ofHom (algebraMap P R)) (x₀))
    exact ht.trans (congrArg (structureSheafStalkFromLocalRing B (X) hR x) natural)

/-- The canonical map from the base changed chart to its source strict germ. -/
def affineStrictProjectionTensor : R ⊗[P] (D) →ₐ[P] (A) :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom P R (A))
    (affineStrictProjection B hR x hP) (fun _ _ ↦ Commute.all _ _)

/-- The strict-local projection factors canonically through the parameter
base change, then has ind-étale source on coordinate rings. -/
theorem strictParameterProjection_indEtale :
    letI := (affineStrictProjectionTensor B hR x hP).toRingHom.toAlgebra
    StacksDraft.IndEtale (R ⊗[P] (D)) (A) := by
  let m := affineStrictProjectionTensor B hR x hP
  let := m.toRingHom.toAlgebra
  have : IsScalarTower R (R ⊗[P] (D)) (A) := IsScalarTower.of_algebraMap_eq fun t ↦ by
    change algebraMap R (A) t = m (t ⊗ₜ[P] 1)
    simp [m, affineStrictProjectionTensor]
  exact StacksDraft.indEtale_of_comp (StacksDraft.indEtale_tensorProduct R (affineStrictGerm_indEtale B hP (s)))
    (affineStrictGerm_indEtale B hR x)

section BaseChange

variable (V Ξ : Type) [CommRing V] [CommRing Ξ] [Algebra V P] [Algebra V Ξ]
local notation "C" => R ⊗[P] (D)
local instance : Algebra (C) (A) := (affineStrictProjectionTensor B hR x hP).toRingHom.toAlgebra
local instance : Algebra V (C) := ((algebraMap P (C)).comp (algebraMap V P)).toAlgebra
/-- After any change of the original base, in particular passage to its
geometric generic point, the map of the two affine fibres is ind-étale. -/
theorem strictParameterProjection_baseChange_indEtale :
    letI : Algebra V (A) := ((algebraMap (C) (A)).comp (algebraMap V (C))).toAlgebra
    letI : IsScalarTower V (C) (A) :=
      IsScalarTower.of_algebraMap_eq' («R» := V) (S := (C)) («A» := (A)) rfl
    let g := Algebra.TensorProduct.map (AlgHom.id V Ξ) (IsScalarTower.toAlgHom V (C) (A))
    letI := g.toRingHom.toAlgebra
    StacksDraft.IndEtale (Ξ ⊗[V] (C)) (Ξ ⊗[V] (A)) := by
  let : Algebra V (A) := ((algebraMap (C) (A)).comp (algebraMap V (C))).toAlgebra
  let : IsScalarTower V (C) (A) :=
    IsScalarTower.of_algebraMap_eq' («R» := V) (S := (C)) («A» := (A)) rfl
  let g := Algebra.TensorProduct.map (AlgHom.id V Ξ) (IsScalarTower.toAlgHom V (C) (A))
  let := g.toRingHom.toAlgebra
  exact StacksDraft.indEtale_tensorProduct_right V (C) (A) Ξ (fun _ _ ↦ rfl)
    (strictParameterProjection_indEtale B hR x hP)

end BaseChange

end DimensionGrowth.EtaleNearbyCycles
