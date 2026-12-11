/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticDegreeZero
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactFiltration
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange

/-! Propagation from the coefficient of order two on the arithmetic
Frobenius model. The pullback of a short exact sequence of the original
compactified coefficient sheaves remains exact on the geometric line.
This only calls for a comparison with the direct geometric construction
at the first nonzero precision. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R]
local notation "A" => ModuleCat.{0} R
set_option quotPrecheck false in
local notation "AB" => AddCommGrpCat.{0}
set_option quotPrecheck false in
local notation "UY" => sheafCompose Y.smallEtaleTopology (forget₂ A AB)
set_option quotPrecheck false in
local notation "UX" => sheafCompose X.smallEtaleTopology (forget₂ A AB)
local notation "B" => arithmeticPullback f AB
local notation "M" => arithmeticPullback f A
local notation "C" j => Sheaf.functorH.{0} X.smallEtaleTopology j
local notation "H" j => B ⋙ C j

theorem arithmeticPullback_smul_id (G : Sheaf Y.smallEtaleTopology A) (r : R) :
    (M).map (r • 𝟙 G) = r • 𝟙 ((M).obj G) := by
  let adj := (etaleBaseChange f).sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology
  apply (adj.homEquiv G ((M).obj G)).injective
  rw [adj.homEquiv_unit,adj.homEquiv_unit]
  change adj.unit.app G ≫ (M ⋙ _).map (r • 𝟙 G) = _
  rw [← adj.unit.naturality]
  apply Sheaf.hom_ext
  ext W x
  exact ((adj.unit.app G).hom.app W).hom.map_smul r x

theorem coefficientEnd_forget (G : Sheaf Y.smallEtaleTopology A) (r : R) :
    (UY).map (r • 𝟙 G) = (coefficientEnd G r).asHom := by
  apply Sheaf.hom_ext
  ext W x
  rfl

theorem arithmeticPullbackForget_scalar (G : Sheaf Y.smallEtaleTopology A) (r : R) :
    let a := (arithmeticPullbackForget (R := R) f).app G
    (B).map (coefficientEnd G r).asHom ≫ a.hom = a.hom ≫ (coefficientEnd ((M).obj G) r).asHom := by
  let a := (arithmeticPullbackForget (R := R) f).app G
  have w := (arithmeticPullbackForget (R := R) f).hom.naturality (r • 𝟙 G)
  change (B).map ((UY).map (r • 𝟙 G)) ≫ a.hom = a.hom ≫ (UX).map ((M).map (r • 𝟙 G)) at w
  rw [coefficientEnd_forget, arithmeticPullback_smul_id, coefficientEnd_forget] at w
  exact w

/-- Cohomology after abelian inverse image, with its arithmetic scalar
action, is linearly equivalent to cohomology of the module inverse image. -/
def arithmeticRealizationEquiv (G : Sheaf Y.smallEtaleTopology A) (j : ℕ) :
    realizedModule (H j) G ≃ₗ[R] (moduleCohomology ((M).obj G) j) := by
  let a := (arithmeticPullbackForget (R := R) f).app G
  let t := (C j).mapIso a
  let b : ↑(realizedModule (H j) G) →ₗ[R] (moduleCohomology ((M).obj G) j) := {
    __ := Sheaf.H.map a.hom j
    map_smul' := fun r x ↦
      (Sheaf.H.map_comp_apply ((B).map (coefficientEnd G r).asHom) a.hom x).symm.trans
        ((congrArg (fun g ↦ Sheaf.H.map g j x) (arithmeticPullbackForget_scalar f G r)).trans
          (Sheaf.H.map_comp_apply _ _ x)) }
  exact LinearEquiv.ofBijective b ((ConcreteCategory.isIso_iff_bijective t.hom).mp inferInstance)

/-- Scalar-linearity of cohomology of a morphism of module sheaves
with coefficients pulled back from the arithmetic scheme. -/
def realizedLinearMap (T : Sheaf Y.smallEtaleTopology AB ⥤ AB) [T.Additive]
    {F G : Sheaf Y.smallEtaleTopology A} (a : F ⟶ G) :
    realizedModule T F →ₗ[R] realizedModule T G where
  __ := (T.map ((UY).map a)).hom
  map_smul' r x := by
    have w : (coefficientEnd F r).asHom ≫ (UY).map a = (UY).map a ≫ (coefficientEnd G r).asHom := by
      apply Sheaf.hom_ext
      ext W y
      exact (a.hom.app W).hom.map_smul r y
    have comm := T.congr_map w
    rw [Functor.map_comp,Functor.map_comp] at comm
    exact ConcreteCategory.congr_hom comm x

/-- Exactness on the geometric line can be checked after restricting
to each geometric point and using the stalk at the composite point. -/
theorem arithmeticPullback_shortExact (S : ShortComplex (Sheaf Y.smallEtaleTopology AB))
    (short : S.ShortExact) : (S.map B).ShortExact := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms AB).shortExact_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let p := geometricPoint x
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (arithmeticPullbackStalk f AB p).symm)
    (short.map_of_exact (Scheme.pointSmallEtale (p ≫ f)).sheafFiber)

theorem arithmeticRealization_fixedScalar (S : ShortComplex (Sheaf Y.smallEtaleTopology A))
    (short : (S.map (UY)).ShortExact) (j : ℕ) {u : R} {p : ℕ}
    (order : u^p = 1) (unit : IsUnit (p : R))
    (left : ∀ x : realizedModule (H j) S.X₁, u • x = x)
    (right : ∀ x : realizedModule (H j) S.X₃, u • x = x) :
    ∀ x : realizedModule (H j) S.X₂, u • x = x :=
  fixedScalar_of_exact_image («A» := R) (L := realizedModule (H j) S.X₁)
    («M» := realizedModule (H j) S.X₂) (N := realizedModule (H j) S.X₃)
    (realizedLinearMap (H j) S.f) (realizedLinearMap (H j) S.g)
    (fun y hy ↦ Sheaf.H.longSequence_exact₂ (arithmeticPullback_shortExact f _ short) y hy)
    order unit left right

/-- A coefficient-sheaf isomorphism induces a linear isomorphism on
the cohomology with scalars given by their actual endomorphisms. -/
def moduleCohomologyEquiv {F G : Sheaf X.smallEtaleTopology A} (a : F ≅ G) (j : ℕ) :
    moduleCohomology F j ≃ₗ[R] moduleCohomology G j :=
  let g := (C j).mapIso ((UX).mapIso a)
  LinearEquiv.ofBijective (cohomologyLinearMap a.hom j)
    ((ConcreteCategory.isIso_iff_bijective g.hom).mp inferInstance)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "π₀" => pencilLineProjection k
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "Λ" => Integral k
local notation "F" n => compactIntegralSheaf (k := k) m d e C n
set_option quotPrecheck false in
local notation "H" j => arithmeticPullback π₀ AddCommGrpCat ⋙ Sheaf.functorH.{0} _ j

/-- Fixity by a scalar of order invertible at two propagates from
modulo two to every arithmetic cohomology level in the same degree. -/
theorem arithmeticCompact_fixedScalar_fromTwo (j : ℕ) {u : Λ} {p : ℕ}
    (order : u^p = 1) (unit : IsUnit (p : Λ))
    (base : ∀ x : arithmeticCompactLevel m d e 1 j, u • x = x) :
    ∀ n (x : arithmeticCompactLevel m d e n j), u • x = x := by
  have levels (n : ℕ) : ∀ x : realizedModule (H j) (F (n+1)), u • x = x := by
    induction n with
    | zero => exact base
    | succ n ih =>
      obtain ⟨i,r,z,s⟩ := compactModTwoFiltration_proved (k := k) m d e (C) (n+1) (by omega)
      exact arithmeticRealization_fixedScalar π₀ (ShortComplex.mk i r z) s j order unit base ih
  intro n x
  cases n with
  | zero =>
    let y : realizedModule (H j) ((extensionByZero (C).j (Level k 0)).obj (torsionTwistedDual m d e 0 k)) := x
    have eq : modPow k 0 u = 1 := MonoidAlgebra.coeff_injective (Finsupp.ext fun _ ↦
      @Subsingleton.elim (ZMod 1) _ _ _)
    exact (congrArg (fun r : Level k 0 ↦ r • y) eq).trans (one_smul _ y)
  | succ n => exact levels n x

/-- The same propagation kills the specialization of the actual
arithmetic inverse limit, with the geometric Frobenius already defined. -/
theorem arithmeticCompact_zero_fromTwo (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ)
    {u : Λ} {p : ℕ} (order : u^p = 1) (unit : IsUnit (p : Λ))
    (nt : specialize k ι ψ u ≠ 1) (base : ∀ x : arithmeticCompactLevel m d e 1 j, u • x = x) :
    IsZero (arithmeticCompactGroup m d e ι ψ j) := by
  apply extendScalars_zero_of_fixedScalar (specialize k ι ψ) _ nt
  let V := arithmeticCompactDiagram m d e j
  intro x
  apply Concrete.limit_ext V
  intro n
  exact ((limit.π V n).hom.map_smul u x).trans
    (arithmeticCompact_fixedScalar_fromTwo m d e j order unit base n.unop ((limit.π V n) x))

local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "πU" => pencilOpenProjection m d e
local notation "PC" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" n:arg => torsionTwistedDual m d e n k
local notation "Dg" n:arg => torsionTwistedDual (inc m) (inc d) (inc e) n k

/-- Only on the open is a coefficient comparison required. Extension
by zero, étale cohomology, and the restricted integral scalar action
are all transported by the indicated linear isomorphism. -/
def arithmeticCompactLevelEquiv (n j : ℕ)
    (comparison : (arithmeticPullback πU (ModuleCat.{0} (Level k n))).obj (D n) ≅ Dg n) :
    ↑(arithmeticCompactLevel m d e n j) ≃ₗ[Λ] compactIntegralLevel k (inc m) (inc d) (inc e) PC n j := by
  let a := (extensionByZeroArithmeticIso (pencilProjection_isPullback m d e) (Level k n)).app (D n) ≪≫
    (extensionByZero (PC).j _).mapIso comparison
  let b := (arithmeticRealizationEquiv π₀ ((extensionByZero (C).j _).obj (D n)) j).trans
    (moduleCohomologyEquiv a j)
  exact ((ModuleCat.restrictScalars (modPow k n)).mapIso b.toModuleIso).toLinearEquiv

/-- Top vanishing on the compact arithmetic model follows from two
statements at a single precision: comparison of the twisted dual on
the open, and detection of the geometric compact classes modulo two. -/
theorem arithmeticCompactSecond_of_modTwoComparison (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {z : GenericPoint κ} (root : z ^ Fintype.card k - z = algebraMap (RatFunc κ) (GenericPoint κ) RatFunc.X)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (comparison : (arithmeticPullback πU (ModuleCat.{0} (Level k 1))).obj (D 1) ≅ Dg 1)
    (detection : TopDualDetectionAt (k := k) (inc m) (inc d) (inc e) PC 1) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) := by
  obtain ⟨u,hu,order,inv⟩ := levelGlobalDualForms_translation (inc m) (inc d) (inc e)
    (geometricBaseEvaluation m d e) (geometricBaseEvaluation_over m d e) root ι ψ large nt
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two Fact.out).mpr (by omega)
  have unit₂ : IsUnit (p : ℤ_[2]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have unit : IsUnit (p : Λ) := by simpa only [map_natCast] using unit₂.map (algebraMap ℤ_[2] Λ)
  let b := arithmeticCompactLevelEquiv m d e 1 2 comparison
  apply arithmeticCompact_zero_fromTwo m d e ι ψ 2 order unit hu
  intro x
  apply b.injective
  exact (b.map_smul u x).trans (compactTop_fixedScalar_at (inc m) (inc d) (inc e) PC 1 (inv 1) detection (b x))

end DimensionGrowth.FixedSquareEllipticOpen
