/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionModuleReduction

/-! Constant extension of the torsion coefficients of the elliptic pencil.
At an arbitrary separably closed field point the inverse-image stalk and the
stalk of the geometric model identify with the same actual torsion group. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical WeierstrassCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EllipticArtinSchreier

variable {k : Type} [Field k] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "A" => Ring m d e
local notation "S" => Ring (inc m) (inc d) (inc e)
local notation "D" => fixedSquareDiscriminant m d e
local notation "Dg" => fixedSquareDiscriminant (inc m) (inc d) (inc e)

/-- The ring map of the projection between the two discriminant opens. -/
def geometricParameterRingMap : A →+* S :=
  let f := (algebraMap κ[X] S).comp (Polynomial.mapRingHom inc)
  IsLocalization.Away.lift D (show IsUnit (f D) by
    change IsUnit (algebraMap κ[X] S ((D).map inc))
    rw [geometricDiscriminant]
    exact IsLocalization.Away.algebraMap_isUnit Dg)

local notation "ρ" => geometricParameterRingMap m d e

theorem geometricParameterRingMap_comp :
    (ρ).comp (algebraMap k[X] A) = (algebraMap κ[X] S).comp (Polynomial.mapRingHom inc) := by
  unfold geometricParameterRingMap
  apply IsLocalization.Away.lift_comp

theorem pencilOpenProjection_spec : pencilOpenProjection m d e = Spec.map (CommRingCat.ofHom ρ) := rfl

/-- Constant extension of the entire integral equation on the open. -/
theorem geometricParameterRingMap_equation :
    (equation m d e).map ρ = equation (inc m) (inc d) (inc e) := by
  rw [equation, WeierstrassCurve.map_map, geometricParameterRingMap_comp, ← WeierstrassCurve.map_map,
    fixedSquareCurve_map]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
  rfl

variable [NeZero (2:k)] [NeZero (3:k)]
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (h : Ring (algebraMap k (Alg k) m) (algebraMap k (Alg k) d) (algebraMap k (Alg k) e) →+* Ω)
local notation "s" => (Spec.map (CommRingCat.ofHom h) : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of S))
local notation "sh" => Scheme.pointSmallEtale (Ω := Ω) s
local notation "sh₀" => Scheme.pointSmallEtale (Ω := Ω) (Spec.map (CommRingCat.ofHom (h.comp ρ)))
local notation "F" n:arg => torsionModuleSheaf m d e n
local notation "G" n:arg => torsionModuleSheaf (inc m) (inc d) (inc e) n
set_option quotPrecheck false in
local notation "R" n:arg => ModuleCat.{0} (ZMod (2^n))
set_option quotPrecheck false in
local notation "T" n:arg => TwoLevel ((equation (inc m) (inc d) (inc e)).map h).toAffine.Point n

omit [NeZero (2:k)] [NeZero (3:k)] [IsSepClosed Ω] in
theorem pencilOpenProjection_at :
    s ≫ pencilOpenProjection m d e = Spec.map (CommRingCat.ofHom (h.comp ρ)) := by
  rw [pencilOpenProjection_spec, ← Spec.map_comp]
  rfl

def pulledTorsionStalk (n : ℕ) :
    (sh).sheafFiber.obj ((arithmeticPullback (pencilOpenProjection m d e) (R n)).obj (F n)) ≅
      (sh₀).sheafFiber.obj (F n) :=
  (arithmeticPullbackStalk (pencilOpenProjection m d e) (R n) s).app (F n) ≪≫
    pointStalkOfEq (pencilOpenProjection_at m d e h) (F n)

def arithmeticTorsionPointEquiv (n : ℕ) :
    ↑((sh₀).sheafFiber.obj (F n)) ≃ₗ[ZMod (2^n)] T n := by
  let := (h.comp ρ).toAlgebra
  have eq : (equation m d e).map (h.comp ρ) = (equation (inc m) (inc d) (inc e)).map h := by
    rw [← WeierstrassCurve.map_map, geometricParameterRingMap_equation]
  exact (torsionModuleStalk m d e n Ω).trans (EllipticHalving.onTorsionLinear (EllipticHalving.pointCongr eq) n)

def geometricTorsionPointEquiv (n : ℕ) :
    ↑((sh).sheafFiber.obj (G n)) ≃ₗ[ZMod (2^n)] T n :=
  letI := h.toAlgebra
  torsionModuleStalk (inc m) (inc d) (inc e) n Ω

/-- The comparison is characterized by the actual point on the common
Weierstrass fibre, at every precision and at every geometric field point. -/
def pulledTorsionStalkIso (n : ℕ) :
    (sh).sheafFiber.obj ((arithmeticPullback (pencilOpenProjection m d e) (R n)).obj (F n)) ≅
      (sh).sheafFiber.obj (G n) :=
  pulledTorsionStalk m d e h n ≪≫
    ((arithmeticTorsionPointEquiv m d e h n).trans (geometricTorsionPointEquiv m d e h n).symm).toModuleIso

theorem pulledTorsionStalkIso_point (n : ℕ)
    (x : ↑(((sh).sheafFiber («A» := R n)).obj ((arithmeticPullback (pencilOpenProjection m d e) (R n)).obj (F n)))) :
    geometricTorsionPointEquiv m d e h n ((pulledTorsionStalkIso m d e h n).hom x) =
      arithmeticTorsionPointEquiv m d e h n ((pulledTorsionStalk m d e h n).hom x) :=
  (geometricTorsionPointEquiv m d e h n).apply_symm_apply _

end DimensionGrowth.FixedSquareEllipticOpen
