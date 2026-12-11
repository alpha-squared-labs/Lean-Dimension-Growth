/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryLineVectorClass
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients

/-! A single compatible scalar generator gives classes for all coefficient
vectors. On the geometric affine line this identifies its compact top group
with the regular group ring compatibly with the actual coefficient maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "R" a:arg => ZMod (2^a)
local notation "A" V:arg => AddCommGrpCat.of V
variable (K : Type) [Field K] [IsAlgClosed K] (unit : (2 : K) ≠ 0)
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "C" => constantSheaf (P).smallEtaleTopology Ab
local notation "H" => (C) ⋙ Sheaf.functorH.{0} (P).smallEtaleTopology 2
local notation "j" => parameterLineChart K
local notation "cmp" V:arg => affineLineCompactRestriction K ((C).obj (A V)) 0
local notation "ρ" a:arg => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ a)) (R a)

variable (k : Type) [Field k] [Fintype k]
local notation "L" a:arg => Level k a

/-- The regular group ring identifies with the geometric ordinary top group
using the same class construction as its cyclic scalar ring. -/
def projectiveRegularLineClasses (a : ℕ) : (L a) ≃+ (H).obj (A (L a)) := by
  have : Finite (L a) := finite_level k a
  exact AddEquiv.ofBijective _ (projectiveLineVectorClass_bijective K unit a (L a))

/-- The regular coefficients identify with the actual compact top group by
restriction across infinity. The scalar generator is chosen once at each
precision, compatibly throughout the tower. -/
def compactRegularLineClasses (a : ℕ) :
    (L a) ≃+ compactCohomology (j) (openIntegralModel (j) ((C).obj (A (L a)))) 2 :=
  (projectiveRegularLineClasses K unit k a).trans (cmp (L a)).symm

private theorem restrictRegularClass (a : ℕ) (x : L a) :
    (cmp (L a)) (compactRegularLineClasses K unit k a x) = projectiveLineVectorClass K unit a (L a) x :=
  (cmp (L a)).apply_symm_apply _

/-- The actual change of the constant regular coefficients in compact
cohomology, obtained by extension by zero on the fixed geometric line. -/
def compactRegularCoefficientMap {a b : ℕ} (f : (L a) →+ (L b)) :=
  Sheaf.H.map (punctureCoefficientMap (j) ((C).map (AddCommGrpCat.ofHom f))) 2

/-- Every linear coefficient endomorphism acts on the computed top group
by that same endomorphism, including multiplication by every group-ring element. -/
theorem compactRegularLineClasses_linear (a : ℕ) (f : (L a) →ₗ[R a] (L a)) (x : L a) :
    compactRegularCoefficientMap K k f.toAddMonoidHom (compactRegularLineClasses K unit k a x) =
      compactRegularLineClasses K unit k a (f x) := by
  apply (cmp (L a)).injective
  rw [compactRegularCoefficientMap, closedLineRestriction_natural K (AddCommGrpCat.ofHom f.toAddMonoidHom)]
  rw [restrictRegularClass, restrictRegularClass]
  exact projectiveLineVectorClass_map K unit a f x

/-- The regular top trace commutes with the actual quotient from one
binary group ring to the preceding one. -/
theorem compactRegularLineClasses_reduce (a : ℕ) (x : L (a+1)) :
    compactRegularCoefficientMap K k (reduce k a.le_succ).toAddMonoidHom
      (compactRegularLineClasses K unit k (a+1) x) =
      compactRegularLineClasses K unit k a (reduce k a.le_succ x) := by
  apply (cmp (L a)).injective
  rw [compactRegularCoefficientMap, closedLineRestriction_natural K
    (AddCommGrpCat.ofHom (reduce k a.le_succ).toAddMonoidHom)]
  have eq := projectiveLineVectorClass_reduce K unit a (reduce k a.le_succ).toAddMonoidHom
    (fun c y ↦ by
      change reduce k a.le_succ (c • y) = (ρ a) c • reduce k a.le_succ y
      apply MonoidAlgebra.coeffEquiv.injective
      ext i
      change (ρ a) (c * y.coeff i) = (ρ a) c * (ρ a) (y.coeff i)
      exact map_mul _ _ _) x
  rw [restrictRegularClass, restrictRegularClass]
  exact eq

end DimensionGrowth.EndpointOrthogonality
