/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtalePointModulesPullback
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionGeometricSheaf

/-! Constant extension of the finite torsion modules. Linearity of the
coordinate comparison is checked on all residue fields of each test algebra,
using finite unramifiedness to detect equality before reduction. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical TensorProduct WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving
open AffineEtaleStalk EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic) (n : ℕ)
local notation "j" => algebraMap R S
local notation "hs" => baseChart_smooth (S := S) a b c smooth
local notation "hi" => baseChart_half (S := S) i half
local notation "B" => fullAlgebra a b c i half smooth n
local notation "C" => fullAlgebra (j a) (j b) (j c) (j i) hi hs n
local notation "P" => chartPointModules a b c i half smooth n (FractionRing R)
local notation "Q" => chartPointModules (j a) (j b) (j c) (j i) hi hs n (FractionRing S)
local notation "E" => fullAlgebraBaseChart (S := S) a b c i half smooth n
local notation "res" => baseTestFunctor j

/-- The test module obtained by forgetting the new ground ring. -/
def restrictedChartModule (T : CommAlgCat S) : ModuleCat.{0} (ZMod (2^n)) := (P).obj ((res).obj T)

/-- The test module of the directly constructed finite chart. -/
def extendedChartModule (T : CommAlgCat S) : ModuleCat.{0} (ZMod (2^n)) := (Q).obj T
local notation "old" T:arg => restrictedChartModule a b c i half smooth n T
local notation "new" T:arg => extendedChartModule a b c i half smooth n T

def restrictChart (T : CommAlgCat S) (x : new T) : old T := by
  let y : C →ₐ[S] T := x
  refine (show B →ₐ[R] ((res).obj T) from { toRingHom := y.toRingHom.comp (baseChartRingMap E), commutes' := ?_ })
  intro r
  change y (baseChartRingMap E (algebraMap R B r)) = algebraMap S T (j r)
  rw [baseChartRingMap_algebraMap, y.commutes]

local notation "rct" => restrictChart a b c i half smooth n

theorem restrictChart_natural {T U : CommAlgCat S} (u : T ⟶ U) (x : (Q).obj T) :
    rct U ((Q).post u x) = (P).post ((res).map u) (rct T x) := rfl

theorem restrictChart_bijective (T : CommAlgCat S) : Function.Bijective (rct T) := by
  let := ((algebraMap S T).comp j).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let α := (E).symm.arrowCongr (AlgEquiv.refl (R := S) (A₁ := T))
  let β := (Algebra.TensorProduct.liftEquivRight R S B T).symm
  exact (α.trans β).bijective

theorem restrictChart_fieldAdd (F : Type) [Field F] (φ : S →+* F) :
    letI := φ.toAlgebra
    ∀ x y : new (CommAlgCat.of S F), rct (CommAlgCat.of S F) (x+y) =
      rct (CommAlgCat.of S F) x + rct (CommAlgCat.of S F) y := by
  let := φ.toAlgebra
  let := (φ.comp j).toAlgebra
  let := twoNeZeroAbove i half F
  let T := CommAlgCat.of S F
  let lin := rawFieldPointsLinear a b c i half smooth (φ.comp j) n
  let lin' := rawFieldPointsLinear (j a) (j b) (j c) (j i) hi hs φ n
  let := chartGroup a b c i half smooth n (FractionRing R) F
  let := chartModule a b c i half smooth n (FractionRing R) F
  let := chartGroup (j a) (j b) (j c) (j i) hi hs n (FractionRing S) F
  let := chartModule (j a) (j b) (j c) (j i) hi hs n (FractionRing S) F
  have same (x : new T) : lin (rct T x) = lin' x :=
    (rawFieldPointsLinear_apply a b c i half smooth (φ.comp j) n _).trans
      ((fullAlgebraBaseChart_point a b c i half smooth φ n (algebraPointsOver F C x)).trans
        (rawFieldPointsLinear_apply (j a) (j b) (j c) (j i) hi hs φ n x).symm)
  intro x y
  apply lin.injective
  exact (same (x+y)).trans ((lin'.map_add x y).trans
    ((congrArg₂ (·+·) (same x).symm (same y).symm).trans (lin.map_add _ _).symm))

theorem restrictChart_add (T : CommAlgCat S) (x y : new T) :
    rct T (x+y) = rct T x + rct T y := by
  let : Algebra R T := ((algebraMap S T).comp j).toAlgebra
  apply unramifiedPoints_ext (R := R) («B» := B) («C» := (T : Type))
  intro p
  let F := p.asIdeal.ResidueField
  let φ := (algebraMap T p.asIdeal.ResidueField).comp (algebraMap S T)
  let : Algebra S F := φ.toAlgebra
  let u : T ⟶ CommAlgCat.of S F := CommAlgCat.ofHom (R := S) (X := T) (Y := F)
    { toRingHom := algebraMap T p.asIdeal.ResidueField, commutes' := fun _ ↦ rfl }
  let f : (old T) ⟶ old (CommAlgCat.of S F) := (P).post ((res).map u)
  have h : f (rct T (x+y)) = f (rct T x + rct T y) := by
    let U := CommAlgCat.of S F
    let gu : (new T) ⟶ new U := (Q).post u
    have hxy : gu (x+y) = gu x + gu y := gu.hom.map_add x y
    exact (restrictChart_natural a b c i half smooth n u (x+y)).symm.trans
      ((congrArg (rct U) hxy).trans ((restrictChart_fieldAdd a b c i half smooth n F φ _ _).trans
        ((congrArg₂ (fun v w : old U ↦ v+w) (restrictChart_natural a b c i half smooth n u x)
          (restrictChart_natural a b c i half smooth n u y)).trans (f.hom.map_add _ _).symm)))
  apply AlgHom.ext
  intro z
  exact congrArg (fun w : old (CommAlgCat.of S F) ↦ ((P).coord ((res).obj (CommAlgCat.of S F)) w) z) h

/-- Precomposition with the actual doubling map commutes with the chart
comparison on every test algebra, including nonreduced ones. -/
theorem restrictChart_transition (T : CommAlgCat S)
    (x : extendedChartModule a b c i half smooth (n+1) T) :
    restrictChart a b c i half smooth n T
      (chartTransitionHom (j a) (j b) (j c) (j i) hi hs n (FractionRing S) T x) =
      chartTransitionHom a b c i half smooth n (FractionRing R) ((res).obj T)
        (restrictChart a b c i half smooth (n+1) T x) := by
  apply AlgHom.ext
  intro y
  let h := (chartPointModules (j a) (j b) (j c) (j i) hi hs (n+1) (FractionRing S)).coord T x
  exact congrArg (fun b ↦ h b) (fullAlgebraBaseChart_transition a b c i half smooth n y).symm

/-- Restriction and extension of coordinates on arbitrary test algebras,
with the actual elliptic module structures. -/
def chartPointModuleBaseIso : (res) ⋙ (P).functor ≅ (Q).functor := by
  let f (T : CommAlgCat S) : new T →+ old T :=
    AddMonoidHom.mk' (rct T) (restrictChart_add a b c i half smooth n T)
  let u (T : CommAlgCat S) : ↑(new T) ≃ₗ[ZMod (2^n)] ↑(old T) :=
    LinearEquiv.ofBijective ((f T).toZModLinearMap _) (restrictChart_bijective a b c i half smooth n T)
  refine (NatIso.ofComponents (fun T ↦ (u T).toModuleIso) ?_).symm
  intro T U h
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ restrictChart_natural a b c i half smooth n h x)

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.EllipticHalving
open AffineEtaleStalk
variable {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
  (a' b' c' i' : S) (half' : 2*i'=1) (smooth' : (curve a' b' c').IsElliptic)
  (ha : algebraMap R S a = a') (hb : algebraMap R S b = b') (hc : algebraMap R S c = c') (hi : algebraMap R S i = i')

def chartPointModuleBaseOfEq (n : ℕ) : baseTestFunctor (algebraMap R S) ⋙
    (chartPointModules a b c i half smooth n (FractionRing R)).functor ≅
      (chartPointModules a' b' c' i' half' smooth' n (FractionRing S)).functor := by
  subst a' b' c' i'
  exact chartPointModuleBaseIso a b c i half smooth n

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open AffineEtaleStalk EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "A" => Ring m d e
local notation "S" => Ring (inc m) (inc d) (inc e)
local notation "W" => equation m d e
local notation "Wg" => equation (inc m) (inc d) (inc e)
local notation "ρ" => geometricParameterRingMap m d e
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "P" n:arg => torsionPointModules m d e n
local notation "Q" n:arg => torsionPointModules (inc m) (inc d) (inc e) n

def geometricTorsionPointModuleIso (n : ℕ) : baseTestFunctor ρ ⋙ (P n).functor ≅ (Q n).functor :=
  letI := (ρ).toAlgebra
  let eq := geometricParameterRingMap_equation m d e
  EllipticHalving.chartPointModuleBaseOfEq (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e)
    (Wg).a₂ (Wg).a₄ (Wg).a₆ (halfScalar (inc m) (inc d) (inc e))
    (halfScalar_spec (inc m) (inc d) (inc e)) (normalizedElliptic (inc m) (inc d) (inc e))
    (congrArg WeierstrassCurve.a₂ eq) (congrArg WeierstrassCurve.a₄ eq)
    (congrArg WeierstrassCurve.a₆ eq) (geometricParameterRingMap_half m d e) n

local notation "pi₀" => pencilOpenProjection m d e
local notation "Mod" n:arg => ModuleCat.{0} (ZMod (2^n))
local notation "unit₀" n:arg => geometricTorsionPointModuleIso m d e n
local notation "f" n:arg => pointModulePullbackMap ρ (P n) (Q n) (unit₀ n)

/-- On the complete geometric discriminant open, the true inverse image
of the arithmetic finite torsion module sheaf is the directly constructed
finite torsion module sheaf. -/
def geometricTorsionModuleSheafIso (n : ℕ) :
    (arithmeticPullback pi₀ (Mod n)).obj (torsionModuleSheaf m d e n) ≅
      torsionModuleSheaf (inc m) (inc d) (inc e) n :=
  letI := pointModulePullbackMap_isIso ρ (P n) (Q n) (unit₀ n) inferInstance inferInstance
  asIso (f n)

/-- The comparison on every geometric stalk is the evaluation of the
test-algebra coordinate comparison on that very field. -/
theorem geometricTorsionModuleSheafIso_fibre (n : ℕ) (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra S Ω] :
    letI := ((algebraMap S Ω).comp ρ).toAlgebra
    let s := Spec.map (CommRingCat.ofHom (algebraMap S Ω))
    let z := Spec.map (CommRingCat.ofHom ((algebraMap S Ω).comp ρ))
    let e₀ := arithmeticPointStalkIso («A» := Mod n) s pi₀ z (pointBaseSquare ρ Ω)
    e₀.inv.app (P n).moduleSheaf ≫ (Scheme.pointSmallEtale s).sheafFiber.map (geometricTorsionModuleSheafIso m d e n).hom ≫
        ((Q n).stalkLinearEquiv (Ω := Ω) inferInstance).toModuleIso.hom =
      ((P n).stalkLinearEquiv (Ω := Ω) inferInstance).toModuleIso.hom ≫ (unit₀ n).hom.app (CommAlgCat.of S Ω) :=
  pointModulePullbackMap_fibre ρ (P n) (Q n) (unit₀ n) Ω inferInstance inferInstance

end DimensionGrowth.FixedSquareEllipticOpen
