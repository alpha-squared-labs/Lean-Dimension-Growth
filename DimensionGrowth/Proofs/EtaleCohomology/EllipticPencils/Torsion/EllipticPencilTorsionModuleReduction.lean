/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionModuleStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleGerms

/-! Compatibility of the actual finite module sheaves with doubling.
The stalk map is induced by the sheaf morphism and its coefficient
restriction. On a section germ it evaluates the coordinate transition
in the same geometric value field. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel doubleAdd)
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [IsDomain R] (a b c i : R) (half : 2*i=1)
  (smooth : (curve a b c).IsElliptic) (n : ℕ)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosedIn R K]
local notation "B" => fullAlgebra a b c i half smooth
local notation "P" j => chartPointModules a b c i half smooth j K
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of R))
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} (levelReduction n)

def moduleStalkReduction (Φ : GrothendieckTopology.Point.{0} J) :
    Φ.sheafFiber.obj (P (n+1)).moduleSheaf ⟶ (D).obj (Φ.sheafFiber.obj (P n).moduleSheaf) :=
  Φ.sheafFiber.map (torsionModuleTransition a b c i half smooth n K) ≫
    (Φ.sheafFiberCompIso D).hom.app (P n).moduleSheaf

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
local notation "Φ" => AffineEtaleStalk.modulePoint R Ω

theorem moduleStalkReduction_germ {U : (Spec (.of R)).Etale} (x : (Φ).fiber.obj U)
    (s : (P (n+1)).presheaf.obj (op U)) :
    moduleStalkReduction a b c i half smooth n K (Φ) ((P (n+1)).sectionGerm x s) =
      (P n).sectionGerm x ((torsionTransitionPresheaf a b c i half smooth n K).app (op U) s) := by
  let T := (P (n+1)).moduleSheaf
  let S := (P n).moduleSheaf
  let φ := torsionModuleTransition a b c i half smooth n K
  let q := ((Φ).presheafFiberCompIso D).hom.app S.obj
  let v := (toSheafify J (P (n+1)).presheaf).app (op U) s
  have nat := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality φ.hom U x) v
  have res := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_presheafFiberCompIso_hom_app D U x S.obj)
    (φ.hom.app (op U) v)
  have unit := ConcreteCategory.congr_hom (NatTrans.congr_app
    (torsionModuleTransition_unit a b c i half smooth n K) (op U)) s
  exact (congrArg (fun z ↦ q z) nat).trans (res.trans
    (congrArg (fun z ↦ (Φ).toPresheafFiber U x S.obj z) unit))

theorem moduleStalkReduction_coordinates
    (x : ((Φ).sheafFiber (A := ModuleCat.{0} (ZMod (2^(n+1))))).obj (P (n+1)).moduleSheaf) :
    (P n).stalkLinearEquiv (inferInstance : Algebra.Etale R (B n))
        (moduleStalkReduction a b c i half smooth n K (Φ) x) =
      ((P (n+1)).stalkLinearEquiv (inferInstance : Algebra.Etale R (B (n+1))) x :
        B (n+1) →ₐ[R] Ω).comp (fullTransitionAlgebra a b c i half smooth n) := by
  obtain ⟨U,y,s,rfl⟩ := (P (n+1)).exists_sectionGerm x
  rw [moduleStalkReduction_germ]
  let t : (P n).presheaf.obj (op U) := (torsionTransitionPresheaf a b c i half smooth n K).app (op U) s
  exact ((P n).stalkLinearEquiv_germ inferInstance y t).trans
    (congrArg (fun z : B (n+1) →ₐ[R] Ω ↦ z.comp (fullTransitionAlgebra a b c i half smooth n))
      ((P (n+1)).stalkLinearEquiv_germ inferInstance y s).symm)

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k) (n : ℕ)
  (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω]
local notation "A" => Ring m d e
local notation "W" => equation m d e
local notation "Φ" => AffineEtaleStalk.modulePoint A Ω
local notation "P" j => torsionPointModules m d e j

abbrev stalkReduction := EllipticHalving.moduleStalkReduction (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A) (Φ)

/-- At every geometric field point the transition induced by the sheaf
morphism is multiplication by two in the original elliptic curve. -/
theorem torsionModuleStalk_reduction
    (x : ((Φ).sheafFiber («A» := ModuleCat.{0} (ZMod (2^(n+1))))).obj (P (n+1)).moduleSheaf) :
    torsionModuleStalk m d e n Ω (stalkReduction m d e n Ω x) =
      doubleAdd _ n (torsionModuleStalk m d e (n+1) Ω x) := by
  let := EllipticHalving.twoNeZeroAbove (halfScalar m d e) (halfScalar_spec m d e) Ω
  let E := EllipticHalving.fieldLayer (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) Ω
  have h : (curve (W).a₂ (W).a₄ (W).a₆)⁄Ω = W⁄Ω :=
    congrArg (fun V : WeierstrassCurve A ↦ V.map (algebraMap A Ω)) (normalized m d e).symm
  let s := (P (n+1)).stalkLinearEquiv (inferInstance : Algebra.Etale A (fullTorsionAlgebra m d e (n+1))) x
  let t := (P n).stalkLinearEquiv (inferInstance : Algebra.Etale A (fullTorsionAlgebra m d e n))
    (stalkReduction m d e n Ω x)
  apply Subtype.ext
  change EllipticHalving.pointCongr h (E n t).val = (2:ℕ) • EllipticHalving.pointCongr h (E (n+1) s).val
  refine (congrArg (EllipticHalving.pointCongr h) ?_).trans (map_nsmul (EllipticHalving.pointCongr h) 2 _)
  have co := EllipticHalving.moduleStalkReduction_coordinates (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A) x
  exact (congrArg (fun z ↦ (E n z).val) co).trans (congrArg Subtype.val
    (EllipticHalving.fieldLayer_transition (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
      (halfScalar_spec m d e) (normalizedElliptic m d e) Ω n s))

end DimensionGrowth.FixedSquareEllipticOpen
