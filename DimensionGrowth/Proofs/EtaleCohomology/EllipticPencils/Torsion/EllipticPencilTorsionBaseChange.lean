/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModuleTateLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange

/-! The finite torsion module sheaves form a compatible coefficient
system. Extending scalars in the actual doubling morphism from
precision n+1 to precision n recovers the entire lower sheaf. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticArtinSchreier
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k) (n : ℕ)
local notation "S" => Spec (CommRingCat.of (Ring m d e))
local notation "J" => Scheme.smallEtaleTopology (S)
local notation "F" j => torsionModuleSheaf m d e j
local notation "h" => EllipticHalving.levelReduction n

/-- The specific map from the scalar extension of the higher torsion
sheaf is induced by its geometric transition. -/
abbrev torsionBaseChangeMap := extendSheafMap h (torsionModuleReduction m d e n)

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω]
local notation "Φ" => AffineEtaleStalk.modulePoint (Ring m d e) Ω
local notation "W" => equation m d e
local notation "G" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W⁄Ω))

theorem torsionBaseChangeMap_geometric :
    IsIso ((Φ).sheafFiber.map (torsionBaseChangeMap m d e n)) := by
  let V (j : ℕ) := ((Φ).sheafFiber (A := ModuleCat.{0} (ZMod (2^j)))).obj (F j)
  let e' (j : ℕ) := torsionModuleStalk m d e j Ω
  let b := (geometricTorsionBases m d e Ω).some
  let c (j : ℕ) : Module.Basis (Fin 2) (ZMod (2^j)) (V j) := (b.level j).map (e' j).symm
  let g := semilinearStalkMap h (torsionModuleReduction m d e n) (Φ)
  have iso : IsIso (extendModuleMap h g) := extendModuleMap_isIso_of_bases h g (c (n+1)) (c n) fun j ↦ by
    apply (e' n).injective
    change e' n (stalkReduction m d e n Ω ((e' (n+1)).symm (b.level (n+1) j))) =
      e' n ((e' n).symm (b.level n j))
    have tr := torsionModuleStalk_reduction m d e n Ω ((e' (n+1)).symm (b.level (n+1) j))
    have compat : doubleAdd G n (b.level (n+1) j) = b.level n j := by
      rw [← b.project,← b.project]
      exact (b.integral j).property n
    exact tr.trans ((congrArg (doubleAdd G n) ((e' (n+1)).apply_symm_apply _)).trans
      (compat.trans ((e' n).apply_symm_apply _).symm))
  rw [← extendSheafMap_stalk h (torsionModuleReduction m d e n) (Φ)]
  change IsIso ((extendScalarsStalk h (F (n+1)) (Φ)).hom ≫ extendModuleMap h g)
  infer_instance

/-- Finite coefficient compatibility on the entire discriminant open,
including precision zero. -/
instance torsionBaseChangeMap_isIso : IsIso (torsionBaseChangeMap m d e n) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' (S)).jointlyReflectIsomorphisms
    (ModuleCat.{0} (ZMod (2^n)))).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let L := SeparableClosure (Scheme.residueField (S) x)
  let p := geometricPoint x
  let f : Ring m d e →+* L := (Spec.preimage p).hom
  let := f.toAlgebra
  have point : Spec.map (CommRingCat.ofHom (algebraMap (Ring m d e) L)) = p := Spec.map_preimage p
  exact Eq.mp (congrArg (fun z : Spec (.of L) ⟶ S ↦
    IsIso ((Scheme.pointSmallEtale z).sheafFiber.map (torsionBaseChangeMap m d e n))) point)
    (torsionBaseChangeMap_geometric m d e n L)

def torsionCoefficientIso :
    (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0} h)).obj (F (n+1)) ≅ F n :=
  asIso (torsionBaseChangeMap m d e n)

end DimensionGrowth.FixedSquareEllipticOpen
