/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAdicHigherRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioClosedGeometricPoints

/-! A closed-point test for uniform torsion in a relative compact row.
The binary exponent supplied by the adic sheaf is common to the points
and precisions, so conservativity applies to one finite-level endomorphism. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable (B : BigEtaleSite.{0})
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2 ^ (n+1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]


/-- A uniform integral annihilator gives zero rational stalk at every
geometric point, including points above the nonclosed scheme points. -/
theorem adic_rationalStalkZero_of_uniform (F : LAdicSheaf.{0,1} B Y 2) (b : ℕ)
    (kill : (2^b : ℕ) • 𝟙 (LAdicSheaf.padicTower B Y 2 F) = 0) (s : GeometricPoint Y.obj) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 F s) := by
  let Φ := (Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{1} ℤ_[2])
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  have ann (v : LAdicSheaf.stalk B Y 2 F s) : (2^b : ℕ) • v = 0 := by
    apply Subtype.ext
    funext n
    change (2^b : ℕ) • v.val n = 0
    let e := (padicLevelStalkFiberIso s F n).toLinearEquiv
    apply e.injective
    rw [map_nsmul, map_zero]
    exact ConcreteCategory.congr_hom (EtaleCompactSections.coefficientAnnihilator_map Φ
      (show (2^b : ℕ) • 𝟙 ((LAdicSheaf.padicTower B Y 2 F).obj (.op n)) = 0 from
        NatTrans.congr_app kill (.op n))) (e (v.val n))
  have divide (a : ℚ_[2]) : (2^b : ℕ) • (((2 : ℚ_[2])^b)⁻¹ * a) = a := by
    simp [nsmul_eq_mul, pow_ne_zero b (two_ne_zero : (2 : ℚ_[2]) ≠ 0)]
  have zero (v : LAdicSheaf.rationalStalkLeft B Y 2 F s) : v = 0 := by
    induction v using TensorProduct.inductionOn with
    | tmul a x => rw [← divide a,TensorProduct.smul_tmul,ann,TensorProduct.tmul_zero]
    | add _ _ ha hc => rw [ha,hc,add_zero]
  exact ⟨fun u v ↦ (zero u).trans (zero v).symm⟩

/-- On a Jacobson base one geometric point over each closed point tests
uniform integral torsion and hence rational vanishing everywhere. -/
theorem adicTower_uniform_of_closedStalks [JacobsonSpace Y.obj] (F : LAdicSheaf.{0,1} B Y 2)
    (van : ∀ y : closedPoints Y.obj, Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 F
      (geometricPointAt Y.obj y.val))) :
    ∃ b : ℕ, (2^b : ℕ) • 𝟙 (LAdicSheaf.padicTower B Y 2 F) = 0 := by
  let s (y : closedPoints Y.obj) := geometricPointAt Y.obj y.val
  apply adicTower_uniform_of_rationalStalks B F s _ van
  exact conservative_of_closedPoints (fun y ↦ (s y).hom)
    (fun y hy ↦ ⟨⟨y,hy⟩,geometricPointAt_liesOver _ _⟩)

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (f : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- The uniform exponent for a relative compact row can be tested on
points valued in a single algebraically closed extension of the base field.
It therefore applies on the original arithmetic parameter torus. -/
theorem actualCompactRow_zero_of_fieldPoints
    (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (G : LAdicSheaf.{0,1} B X 2) (q : ℕ)
    (van : ∀ s : Spec (.of Ω) ⟶ Y.obj, s ≫ f = Spec.algebraMap k Ω →
      Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 (LAdicSheaf.higherDirectImageShriek B 2 g J G q)
        ⟨Ω,s⟩)) :
    IsZero ((binaryDenominators _).Q.obj (LAdicSheaf.padicTower B X 2 G ⋙
      lowerShriekHomology ℤ_[2] (B.inclusion.map g) J q)) := by
  let s (i : {a : Spec (.of Ω) ⟶ Y.obj // a ≫ f = Spec.algebraMap k Ω}) : GeometricPoint Y.obj := ⟨Ω,i.val⟩
  exact actualCompactRow_zero_of_rationalStalks B g J G q s
    (conservative_of_fieldExtensionPoints (Ω:=Ω) f) (fun i ↦ van i.val i.property)

end DimensionGrowth.RatioLeray
