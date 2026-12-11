/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionLisseModels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PadicIntegerRingExtensionLattice
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafScalarSplitting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformCoefficientExtension

/-! Finite inclusions of coefficient fields on the actual integer rings,
their positive precisions, and the lisse sheaves of a single model. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
open scoped MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} (EF : E ≤ F)
local notation "O" K:arg => integralClosure ℤ_[2] K
local notation "I" K:arg => Ideal.span ({2} : Set (O K))
local notation "A" K:arg n:arg => extensionIntegerLevel K n

/-- The map of integer rings induced by the specified inclusion. -/
def extensionIntegerInclusion : O E →+* O F := by
  letI := (IntermediateField.inclusion EF).toAlgebra
  haveI : IsScalarTower ℚ_[2] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact padicIntegerRingMap 2 E F

/-- The scalar map at a fixed positive precision along an inclusion of
coefficient fields. -/
def extensionLevelInclusion (n : ℕ) : A E n →+* A F n :=
  Ideal.quotientMap ((I F)^(n+1)) (extensionIntegerInclusion EF) (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat])

theorem extensionLevelInclusion_reduce {s t : ℕ} (st : s ≤ t) (a : A E t) :
    extensionIntegerReduce F st (extensionLevelInclusion EF t a) =
      extensionLevelInclusion EF s (extensionIntegerReduce E st a) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

theorem extensionLevelInclusion_character {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (inc : characterCoefficientField ι ψ ≤ E) (n : ℕ) (a : k) :
    extensionLevelInclusion EF n (extensionIntegerCharacter ι ψ E inc n a) =
      extensionIntegerCharacter ι ψ F (inc.trans EF) n a := by
  change extensionLevelInclusion EF n (extensionIntegerLevelMap ι ψ E inc n (originalOrderCharacter ι ψ n a)) =
    extensionIntegerLevelMap ι ψ F (inc.trans EF) n (originalOrderCharacter ι ψ n a)
  obtain ⟨v,h⟩ := Ideal.Quotient.mk_surjective (originalOrderCharacter ι ψ n a)
  rw [←h]
  rfl

variable [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]

private theorem quotientCoordinates (n : ℕ) (J : Ideal (O E)) (L : Ideal (O F))
    (hJ : J = Ideal.span {(2 : O E)^(n+1)}) (hI : L = Ideal.span {(2 : O F)^(n+1)})
    (inc : J ≤ L.comap (extensionIntegerInclusion EF)) :
    let φ := Ideal.quotientMap L (extensionIntegerInclusion EF) inc
    ∃ (d : ℕ) (b : Fin d → (O F) ⧸ L) (p : Fin d → ((O F) ⧸ L) →+ ((O E) ⧸ J)),
      (∀ i c z, p i (φ c * z) = c * p i z) ∧
      (∀ i j, p j (b i) = if i = j then 1 else 0) ∧
      ∀ z, ∑ i, φ (p i z) * b i = z := by
  subst J
  subst L
  let := (IntermediateField.inclusion EF).toAlgebra
  have : IsScalarTower ℚ_[2] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact exists_padicIntegerRing_quotient_coordinates 2 E F (n+1)
    (span_natCast_pow_le_comap_padicIntegerRingMap 2 E F (n+1))

/-- Finite free coordinates after reducing the integer extension; they
describe the scalar multiplication at this precision even under ramification. -/
theorem extensionLevelInclusion_coordinates (n : ℕ) :
    ∃ (d : ℕ) (b : Fin d → A F n) (p : Fin d → (A F n →+ A E n)),
      (∀ i c z, p i (extensionLevelInclusion EF n c * z) = c * p i z) ∧
      (∀ i j, p j (b i) = if i = j then 1 else 0) ∧
      ∀ z, ∑ i, extensionLevelInclusion EF n (p i z) * b i = z := by
  have inc : (I E)^(n+1) ≤ ((I F)^(n+1)).comap (extensionIntegerInclusion EF) := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]
  exact quotientCoordinates EF n _ _ (Ideal.span_singleton_pow _ _) (Ideal.span_singleton_pow _ _) inc

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
    {r : ℕ} {σ : EtaleFundamentalGroup X.obj x →* GL (Fin r) (PadicAlgCl 2)} (M : CommonFieldIntegralModel σ E)
local notation "f" n:arg => extensionLevelInclusion EF n

/-- The lisse sheaf after mapping the original lattice's matrices into the
larger precision ring. -/
abbrev extensionEnlargedLisseSheaf (n : ℕ) : EtaleModules.{0,0} (A F n) X.obj :=
  (lisseEtaleSheaf B X x (A F n)).obj (matrixContinuousModule.{1,1} (A F n)
    ((GeneralLinearGroup.map (f n)).comp (extensionModelMonodromy M n))
    (isOpen_ker_generalLinearGroupMap_comp (f n) _ (M.level_open n)))

/-- Restriction of the enlarged sheaf splits into copies of the original
lisse sheaf. The formula includes the action of every scalar in the larger
ring via its multiplication matrix in the very same coordinates. -/
theorem extensionEnlargedLisseSheaf_splitting (n : ℕ) :
    ∃ (d : ℕ) (b : Fin d → A F n) (p : Fin d → (A F n →+ A E n)),
      (∀ i c z, p i ((f n) c * z) = c * p i z) ∧
      (∀ i j, p j (b i) = if i = j then 1 else 0) ∧ (∀ z, ∑ i, (f n) (p i z) * b i = z) ∧
      ∃ u v, EtaleModuleScalarSplitting (f n) (fun o k i ↦ p k (o * b i))
        (extensionEnlargedLisseSheaf EF B X x M n) (extensionModelLisseSheaf B X x M n) u v := by
  obtain ⟨d,b,p,lin,coord,span⟩ := extensionLevelInclusion_coordinates EF n
  exact ⟨d,b,p,lin,coord,span,_,_,etaleModuleScalarSplitting_lisseEtaleSheaf B X x (f n)
    b p lin coord span (M.level_open n) (isOpen_ker_generalLinearGroupMap_comp (f n) _ (M.level_open n))⟩

end DimensionGrowth.Fourier
