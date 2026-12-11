/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineTraitNearbySupport
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitAffineChartBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyEtaleChart
public import Mathlib.RingTheory.KrullDimension.Zero

/-! SGA 7 I, Exposé I, 4.2(ii), in the positive top degree on a Jacobson
closed member. This is the support input needed for Katz, Theorem 13. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)]
local notation "K" => FractionRing D
local notation "Ω" => AlgebraicClosure (FractionRing D)
local instance criticalGenericAlgebra : Algebra D Ω := ((algebraMap (K) Ω).comp (algebraMap D (K))).toAlgebra
attribute [local instance 2100] Algebra.toSMul
local instance criticalGenericTower : IsScalarTower D (K) Ω :=
  IsScalarTower.of_algebraMap_eq' (R := D) (S := (K)) (A := Ω) rfl
variable {X U Z : Scheme.{0}} (f : X ⟶ Spec (.of D)) [LocallyOfFiniteType f] [Flat f]
  (η : U ⟶ Spec (.of (AlgebraicClosure (FractionRing D)))) (j : U ⟶ X)
  (sq : IsPullback η j (Spec.map (CommRingCat.ofHom
    ((algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).comp (algebraMap D (FractionRing D))))) f)
  (i : Z ⟶ X)
variable {Λ : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
  (odd : p ≠ 2) (unit : IsUnit (p : Λ))
local notation "N" => ModuleCat.{0} Λ

include sq odd unit in
/-- A nonzero nearby stalk determines an affine neighbourhood of its centre
on which the dimension of the point closure plus the cohomological degree
is at most the geometric generic dimension bound. -/
theorem trait_nearby_affinePointBound (special : ∀ y : Z, f (i y) = closedPoint D)
    (F : Sheaf X.smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (n q : ℕ) (dim : topologicalKrullDim U ≤ n) (pos : 0 < q) (y : Z)
    (nonzero : ¬ IsZero ((Scheme.pointSmallEtale (geometricPoint y)).sheafFiber.obj
      ((nearby j i F).homology (q : ℤ)))) :
    ∃ (R : CommRingCat.{0}) (v : Spec R ⟶ X) (_ : IsOpenImmersion v) (t : Spec R) (k : ℕ),
      v t = i y ∧ ringKrullDim (R ⧸ t.asIdeal) = k ∧ k + q ≤ n := by
  let s := geometricPoint y
  let V := X.affineCover.X (X.affineCover.idx (i y))
  let w : V ⟶ X := X.affineCover.f (X.affineCover.idx (i y))
  let R := Γ(V, ⊤)
  let v : Spec R ⟶ X := V.isoSpec.inv ≫ w
  have sy : (s ≫ i) default = i y := by rw [Scheme.Hom.comp_apply, geometricPoint_image]
  obtain ⟨t, ht⟩ : i y ∈ Set.range w := X.affineCover.covers (i y)
  have inside : (s ≫ i) default ∈ Set.range v := by
    refine ⟨V.isoSpec.hom t, ?_⟩
    have cancel : V.isoSpec.inv (V.isoSpec.hom t) = t := congrArg (fun l : V ⟶ V ↦ l t) V.isoSpec.hom_inv_id
    exact ((congrArg w cancel).trans ht).trans sy.symm
  let s' := liftPointToOpen v (s ≫ i) inside
  have fac : s' ≫ v = s ≫ i := liftPointToOpen_fac v (s ≫ i) inside
  have val : v (s' default) = i y := (congrArg (fun l : Spec (.of (SeparableClosure (Z.residueField y))) ⟶ X ↦ l default) fac).trans sy
  let : Algebra D R := (Spec.preimage (v ≫ f)).hom.toAlgebra
  have chartBase : v ≫ f = Spec.algebraMap D R := (Spec.map_preimage (v ≫ f)).symm
  have ft : LocallyOfFiniteType (Spec.algebraMap D R) := chartBase ▸ inferInstanceAs (LocallyOfFiniteType (v ≫ f))
  have fl : Flat (Spec.algebraMap D R) := chartBase ▸ inferInstanceAs (Flat (v ≫ f))
  have : Algebra.FiniteType D R := RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  have : Module.Flat D R := RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp fl)
  have : Module.IsTorsionFree D R := Module.Flat.isTorsionFree
  let π := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := R)).toRingHom)
  have diagram : ∃ b : Spec (.of (Ω ⊗[D] R)) ⟶ U, IsPullback π b v j :=
    affineTrait_chartPullback D Ω R f η j sq v chartBase
  obtain ⟨b, chart⟩ := diagram
  let z := algebraicallyClosedPoint s'
  have zval : z.hom default = s' default := congrArg s' (Subsingleton.elim _ _)
  have closed : Ideal.comap (algebraMap D R) (z.hom default).asIdeal = maximalIdeal D := by
    have pointEq : (Spec.algebraMap D R) (z.hom default) = closedPoint D :=
      (congrArg (fun l : Spec R ⟶ Spec (.of D) ↦ l (z.hom default)) chartBase.symm).trans
        ((congrArg (fun t : Spec R ↦ f (v t)) zval).trans ((congrArg f val).trans (special y)))
    exact congrArg (fun t : Spec (.of D) ↦ t.asIdeal) pointEq
  obtain ⟨k, _, pointDim, _⟩ := specialPoint_normalizedProjection D R z closed
  have le : k + q ≤ n := by
    by_contra! big
    let pull := arithmeticPullback v (N)
    have hdim := affineTrait_openChart_dimension D (K) Ω R f η j sq v chartBase n dim
    have h := affineTrait_nearbyStalk_zero D R odd unit (𝟙 _) z closed (pull.obj F) a
      (coefficientAnnihilator_map pull ann) k (n-k) q pointDim
      (hdim.trans (by exact_mod_cast (show n ≤ k + (n-k) by omega))) (by omega)
    have van := (geometricStalk_zero_iff_extension s' (Spec.map (CommRingCat.ofHom
      (algebraMap _ (AlgebraicClosure (SeparableClosure (Z.residueField y)))))) _).mpr h
    exact nonzero (van.of_iso (nearbyStalk_etaleChart i chart (𝟙 _) s s' (by simpa using fac.symm) F q))
  exact ⟨R, v, inferInstance, s' default, k, val,
    (congrArg (fun t : Spec R ↦ ringKrullDim (R ⧸ t.asIdeal)) zval).symm.trans pointDim, le⟩

variable [IsClosedImmersion i] [JacobsonSpace Z]

include sq odd unit in
/-- On a flat finite-type trait family of geometric generic dimension at
most n, the positive degree-n nearby cycles have zero-dimensional support on
the closed member, for coefficients killed by a fixed power of two. -/
theorem trait_nearby_criticalSupport (special : ∀ y : Z, f (i y) = closedPoint D)
    (F : Sheaf X.smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (n : ℕ) (dim : topologicalKrullDim U ≤ n) (pos : 0 < n) :
    supportDimLE ((nearby j i F).homology (n : ℤ)) 0 := by
  intro y nonzero
  obtain ⟨R, v, _, t, k, val, pointDim, le⟩ :=
    trait_nearby_affinePointBound D f η j sq i odd unit special F a ann n n dim pos y nonzero
  have zero : k = 0 := by omega
  have : Ring.KrullDimLE 0 (R ⧸ t.asIdeal) := Ring.krullDimLE_iff.mpr (by
    simpa only [zero, Nat.cast_zero] using pointDim.le)
  have pointClosed : IsClosed ({t} : Set (Spec R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain)
  have locally : IsLocallyClosed ({i y} : Set X) := by
    rw [← val, ← Set.image_singleton]
    exact pointClosed.isLocallyClosed.image v.isOpenEmbedding.isInducing v.isOpenEmbedding.isOpen_range.isLocallyClosed
  have closedY : IsClosed ({y} : Set Z) := isClosed_singleton_of_isLocallyClosed_singleton (by
    have eq : i ⁻¹' ({i y} : Set X) = {y} := by
      ext t
      exact i.isClosedEmbedding.injective.eq_iff
    exact eq ▸ locally.preimage i.continuous)
  refine ⟨0, ?_, le_rfl⟩
  rw [closedY.closure_eq]
  exact topologicalKrullDim_zero_of_discreteTopology _

end DimensionGrowth.EtaleNearbyCycles
