/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineTraitProjectedStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecialPointNormalization

/-! SGA 7 I, Exposé I, 4.2(ii) for affine flat finite-type families over
a strictly henselian discrete valuation ring, with binary torsion. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (D R : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)]
  [CommRing R] [Algebra D R] [Algebra.FiniteType D R] [Module.IsTorsionFree D R]
local notation "K" => FractionRing D
local notation "Ω" => AlgebraicClosure (FractionRing D)
local instance nearbySupportGeometricAlgebra : Algebra D Ω := ((algebraMap (K) Ω).comp (algebraMap D (K))).toAlgebra
local notation "U" => Spec (.of (Ω ⊗[D] R))
local notation "π" => Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := R)).toRingHom)
variable {Λ : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
  (odd : p ≠ 2) (unit : IsUnit (p : Λ))
local notation "N" => ModuleCat.{0} Λ
include odd unit

/-- For a point of closure dimension k on the special fibre, if the
original generic fibre has dimension at most k+d, higher direct-image
stalks on the geometric generic member vanish above d. -/
theorem affineTrait_higherStalk_zero (x : GeometricPoint (Spec (.of R)))
    (special : Ideal.comap (algebraMap D R) (x.hom default).asIdeal = maximalIdeal D)
    (F : Sheaf (U).smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (k d q : ℕ) (pointDim : ringKrullDim (R ⧸ (x.hom default).asIdeal) = k)
    (dim : ringKrullDim ((K) ⊗[D] R) ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((Scheme.pointSmallEtale x.hom).sheafFiber.obj (((push (π) Λ).rightDerived q).obj F)) := by
  obtain ⟨t, v, eqDim, centre⟩ := specialPoint_normalizedProjection D R x special
  have eq : t = k := by exact_mod_cast eqDim.symm.trans pointDim
  subst t
  let P := MvPolynomial (Fin k) D
  let : Algebra P R := (MvPolynomial.aeval (R := D) v).toRingHom.toAlgebra
  have : IsScalarTower D P R := IsScalarTower.of_algebraMap_eq fun d ↦
    (MvPolynomial.aeval_C v d).symm
  let charts : Set Scheme.{0} := {Spec (.of R), Spec (.of P)}
  let B := BigEtaleSite.ofSet charts
  have hR : B.Contains (Spec (.of R)) := BigEtaleSite.contains_ofSet _ (by simp [charts])
  have hP : B.Contains (Spec (.of P)) := BigEtaleSite.contains_ofSet _ (by simp [charts])
  exact affineProjectedHigherStalk_zero D k R B hR x hP centre odd unit F a ann d q dim high

/-- The same local dimension bound for RΨ with the original coefficients
and an actual geometric point on the closed member. -/
theorem affineTrait_nearbyStalk_zero {Z : Scheme.{0}} (i : Z ⟶ Spec (.of R)) (z : GeometricPoint Z)
    (special : Ideal.comap (algebraMap D R) ((z.map i).hom default).asIdeal = maximalIdeal D)
    (F : Sheaf (Spec (.of R)).smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (k d q : ℕ) (pointDim : ringKrullDim (R ⧸ ((z.map i).hom default).asIdeal) = k)
    (dim : ringKrullDim ((K) ⊗[D] R) ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((nearby (π) i F).homology (q : ℤ))) := by
  let pull := arithmeticPullback (π) (N)
  have van := affineTrait_higherStalk_zero D R odd unit (z.map i) special (pull.obj F) a
    (coefficientAnnihilator_map pull ann) k d q pointDim dim high
  exact van.of_iso ((Scheme.pointSmallEtale z.hom).sheafFiber.mapIso (nearbyCohomology (π) i F q) ≪≫
    (arithmeticPullbackStalk i (N) z.hom).app _)

/-- The SGA support bound on the original closed member. For every
positive degree q, the dimension of the support is at most n-q. -/
theorem affineTrait_nearby_supportDimLE {Z : Scheme.{0}} (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (special : ∀ y : Z, Ideal.comap (algebraMap D R) (i y).asIdeal = maximalIdeal D)
    (F : Sheaf (Spec (.of R)).smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (n q : ℕ) (dim : ringKrullDim ((K) ⊗[D] R) ≤ (n : WithBot ℕ∞)) (pos : 0 < q) :
    supportDimLE ((nearby (π) i F).homology (q : ℤ)) ((n : ℤ) - q) := by
  intro y nonzero
  let s := geometricPoint y
  let z := algebraicallyClosedPoint s
  let x := z.map i
  have centre : x.hom default = i y := by
    change i (s _) = i y
    exact (congrArg (fun t ↦ i (s t)) (Subsingleton.elim _ default)).trans (congrArg i (geometricPoint_image y))
  have closed : Ideal.comap (algebraMap D R) (x.hom default).asIdeal = maximalIdeal D := by rw [centre]; exact special y
  obtain ⟨k, _, pointDim, _⟩ := specialPoint_normalizedProjection D R x closed
  have le : k+q ≤ n := by
    by_contra! big
    have van := affineTrait_nearbyStalk_zero D R odd unit i z closed F a ann k (n-k) q pointDim
      (dim.trans (by exact_mod_cast (show n ≤ k + (n-k) by omega))) (by omega)
    exact nonzero ((geometricStalk_zero_iff_extension s
      (Spec.map (CommRingCat.ofHom (algebraMap _ (AlgebraicClosure (SeparableClosure (Z.residueField y)))))) _).mpr van)
  refine ⟨k, ?_, by omega⟩
  have maps : Set.MapsTo i ({y} : Set Z) ({i y} : Set (Spec (.of R))) := by simp [Set.MapsTo]
  have bound := (i.isClosedEmbedding.isEmbedding.restrict (maps.closure i.continuous)).isInducing.topologicalKrullDim_le
  rw [affinePoint_closureDimension, ← centre, pointDim] at bound
  exact bound

end DimensionGrowth.EtaleNearbyCycles
