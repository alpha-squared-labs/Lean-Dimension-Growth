/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyAffineDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyProjection
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingFiniteSupport
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksSiteCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Absolute

/-! Coefficients in the affine vanishing step of SGA 7 I, Exposé I, 4.2(i).
On each étale neighbourhood, compare derived module sections with the
cohomology of its lifted abelian sheaf in the universe of Stacks 0F0V. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleSiteComparison
open Stacks.Cohomology.CoefficientLift
namespace DimensionGrowth.EtaleNearbyCycles

set_option quotPrecheck false
variable {R : Type} [CommRing R] {U : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{1}
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) AddCommGrpCat.uliftFunctor.{1,0}
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology Ab) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
local instance (S : Scheme.{0}) : S.smallEtaleTopology.PreservesSheafification
    AddCommGrpCat.uliftFunctor.{1,0} := (smallEtaleCoefficientLiftProperties S).1
local instance (S : Scheme.{0}) : (L S).PreservesInjectiveObjects :=
  (smallEtaleCoefficientLiftProperties S).2

/-- All cohomological degrees on an actual test object, including
non-flat coefficient rings such as ℤ/ℓᵐ. -/
def objectSectionsLiftedCohomology (W : U.Etale) (G : Sheaf U.smallEtaleTopology M) (q : ℕ) :
    ↑((((sheafSections U.smallEtaleTopology M).obj (op W)).rightDerived q).obj G) ≃+
      Sheaf.H.{1} ((L W.left).obj (underlyingAbelian ((arithmeticPullback W.hom M).obj G))) q :=
  (EtaleSlice.etaleObjectCohomology W G q).toLinearEquiv.toAddEquiv.trans
    ((EndpointOrthogonality.geometricModuleDerivedSections _ q).addCommGroupIsoToAddEquiv.trans
      (sheafHUliftAddEquiv.{0,0,1,1} W.left.smallEtaleTopology _ q))

/-- A single annihilator for the coefficient ring kills every section of the
lifted sheaf, on every étale object, including restrictions of the sheaf. -/
theorem liftedCoefficient_annihilator (G : Sheaf U.smallEtaleTopology M) (N : ℕ)
    (ann : (N : R) = 0) (W : U.Etale)
    (x : ((L U).obj (underlyingAbelian G)).obj.obj (op W)) : N • x = 0 := by
  have killed (y : G.obj.obj (op W)) : N • y = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R, ann, zero_smul]
  exact ULift.ext (killed x.down)

/-- The finite-precision sheaf satisfies the torsion predicate used by
Stacks 0F0Q and 0F0V. The same positive integer works on the maximal sieve. -/
theorem liftedCoefficient_torsion (G : Sheaf U.smallEtaleTopology M) (N : ℕ)
    (pos : 0 < N) (ann : (N : R) = 0) :
    Stacks.Torsion.torsionSheafProperty U.smallEtaleTopology ((L U).obj (underlyingAbelian G)) := by
  intro W x
  exact ⟨⊤, U.smallEtaleTopology.top_mem W, fun T f _ ↦
    ⟨N, pos, liftedCoefficient_annihilator G N ann T _⟩⟩

/-- The field term in the Stacks affine inequality is zero over the
geometric generic field. This also covers abelian sheaves in the upper universe. -/
theorem geometricField_cohomologicalDimension (Ω : Type) [Field Ω] [IsSepClosed Ω] :
    (Spec (.of Ω)).etaleCohomologicalDimension = 0 := by
  let S := Spec (.of Ω)
  let J := S.smallEtaleTopology
  let G := Sheaf.Γ J Ab
  let t : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let P := Scheme.pointSmallEtale (𝟙 S)
  let corep : P.fiber.CorepresentableBy (baseObject S) :=
    { homEquiv := (Scheme.Etale.forgetFullyFaithful S).homEquiv
      homEquiv_comp := fun _ _ ↦ (Scheme.Etale.forget S).map_comp _ _ }
  let e : G ≅ P.sheafFiber (A := Ab) := Sheaf.ΓNatIsoSheafSections J Ab t ≪≫
    Functor.isoWhiskerLeft _ (P.presheafFiberIsoOfIsInitial Ab _ (Functor.Elements.isInitialOfCorepresentableBy corep))
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso e.symm
  have : G.Additive := G.additive_of_preserves_binary_products
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  have : EnoughInjectives (Sheaf J Ab) := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _
  refine le_antisymm ?_ (by exact zero_le)
  apply S.etaleCohomologicalDimension_le
  intro A _ q hq
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by intro h; simp [h] at hq)
  let I := InjectiveResolution.of A
  have z : IsZero ((G.rightDerived (r+1)).obj A) := by
    apply IsZero.of_iso _ (I.isoRightDerivedObj G (r+1))
    exact ((I.cocomplex_exactAt_succ r).map G).isZero_homology
  exact AddCommGrpCat.subsingleton_of_isZero (z.of_iso
    ((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0,0,1} J (r+1)).app A).symm)

/-- The zero-variable polynomial ring gives the starting affine space
for the geometric induction. -/
theorem affineZeroSpace_cohomologicalDimension (Ω : Type) [Field Ω] [IsSepClosed Ω] :
    (Spec (.of (MvPolynomial (Fin 0) Ω))).etaleCohomologicalDimension = 0 := by
  let e := (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)).toRingEquiv
  let : Field (MvPolynomial (Fin 0) Ω) := (e.toMulEquiv.isField (Field.toIsField Ω)).toField
  have : IsSepClosed (MvPolynomial (Fin 0) Ω) := IsSepClosed.of_ringEquiv e.symm
  exact geometricField_cohomologicalDimension (MvPolynomial (Fin 0) Ω)

/-- Noether normalization of a finite-type affine chart. For the empty
chart we use its finite map to affine zero-space. -/
theorem finiteProjection_to_affineSpace {K : Type} [Field K] {V : Scheme.{0}} [IsAffine V]
    (f : V ⟶ Spec (.of K)) [LocallyOfFiniteType f] (n : ℕ) (dim : topologicalKrullDim V ≤ n) :
    ∃ d ≤ n, ∃ π : V ⟶ Spec (.of (MvPolynomial (Fin d) K)), IsFinite π ∧
      π ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = f := by
  let e := V.isoSpec
  let g := Spec.preimage (e.inv ≫ f)
  let B := Γ(V,⊤)
  let : Algebra K B := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) :=
    (Spec.map_preimage _).symm ▸ (inferInstanceAs (LocallyOfFiniteType (e.inv ≫ f)))
  have : Algebra.FiniteType K B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  have mk (d : ℕ) (hd : d ≤ n) (a : MvPolynomial (Fin d) K →ₐ[K] B) (finite : a.Finite) :
      ∃ d ≤ n, ∃ π : V ⟶ Spec (.of (MvPolynomial (Fin d) K)), IsFinite π ∧
        π ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = f := by
    let m := CommRingCat.ofHom a.toRingHom
    have : IsFinite (Spec.map m) := (IsFinite.SpecMap_iff m).2 finite
    refine ⟨d, hd, e.hom ≫ Spec.map m, inferInstance, ?_⟩
    have eq : CommRingCat.ofHom MvPolynomial.C ≫ m = g := by
      ext z
      exact a.commutes z
    rw [Category.assoc, ← Spec.map_comp, eq, Spec.map_preimage, e.hom_inv_id_assoc]
  cases subsingleton_or_nontrivial B with
  | inl h =>
    let a := MvPolynomial.aeval (R := K) (fun _ : Fin 0 ↦ (0 : B))
    exact mk 0 (Nat.zero_le _) a (RingHom.Finite.of_surjective _ (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩))
  | inr h =>
    obtain ⟨d,a,inj,finite⟩ := exists_finite_inj_algHom_of_fg K B
    have rank : ringKrullDim B = d := by
      algebraize [a.toRingHom]
      have : FaithfulSMul (MvPolynomial (Fin d) K) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
      have : Module.Finite (MvPolynomial (Fin d) K) B := finite
      simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
        using dimension_eq_of_integral_extension (R := MvPolynomial (Fin d) K) (A := B)
    have hle : ringKrullDim B ≤ n := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq.symm.trans_le dim
    exact mk d (by rw [rank] at hle; exact_mod_cast hle) a finite

/-- A finite projection identifies the cohomology of a lifted coefficient
sheaf with that of its actual finite direct image on the target. -/
def finiteProjection_liftedCohomology {V S : Scheme.{0}} (π : V ⟶ S) [IsFinite π]
    (H : Sheaf V.smallEtaleTopology M) (q : ℕ) :
    Sheaf.H.{1} ((L V).obj (underlyingAbelian H)) q ≃+
      Sheaf.H.{1} ((L S).obj (underlyingAbelian ((EtaleBaseChange.push π R).obj H))) q :=
  (sheafHUliftAddEquiv.{0,0,1,1} V.smallEtaleTopology _ q).symm.trans
    ((finiteDirectImageCohomology π (EtaleBaseChange.finite_coverLiftNeighborhoods π)
      (underlyingAbelian H) q).symm.trans (sheafHUliftAddEquiv.{0,0,1,1} S.smallEtaleTopology _ q))

/-- The affine bound on standard spaces gives vanishing of module-valued
derived sections on every affine finite-type chart over a separably closed field. -/
theorem affineSections_zero_of_affineSpace_bound {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : (N : R) = 0)
    (d q : ℕ) (dim : topologicalKrullDim X ≤ d) (high : d < q)
    (spaces : ∀ e, 0 < e → e ≤ d → (Spec (.of (MvPolynomial (Fin e) Ω))).etaleCohomologicalDimension ≤ e) :
    IsZero ((((sheafSections X.smallEtaleTopology M).obj (op (baseObject X))).rightDerived q).obj F) := by
  obtain ⟨e, he, π, hπ, _⟩ := finiteProjection_to_affineSpace f d dim
  let S := Spec (.of (MvPolynomial (Fin e) Ω))
  let G := (EtaleBaseChange.push π R).obj F
  have cd : S.etaleCohomologicalDimension ≤ e := by
    by_cases h : e = 0
    · subst e
      exact (affineZeroSpace_cohomologicalDimension Ω).le
    · exact spaces e (Nat.pos_of_ne_zero h) he
  have := (S.etaleCohomologicalDimension_le_iff e).mp cd
    ((L S).obj (underlyingAbelian G)) (liftedCoefficient_torsion G N pos ann) q
    (by exact_mod_cast he.trans_lt high)
  let sections := (EndpointOrthogonality.geometricModuleDerivedSections F q).addCommGroupIsoToAddEquiv
  let lift := sheafHUliftAddEquiv.{0,0,1,1} X.smallEtaleTopology (underlyingAbelian F) q
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ((sections.trans (lift.trans (finiteProjection_liftedCohomology π F q))).injective.subsingleton)

variable {X Z : Scheme.{0}} (j : U ⟶ X) [IsAffineHom j] (i : Z ⟶ X)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : U ⟶ Spec (.of Ω))
  [LocallyOfFiniteType g]

include g in
/-- Apply an affine cohomology bound for abelian sheaves killed by N over
the geometric generic field. This gives the upper bound for the project's
nearby cycles with the original module coefficients. -/
theorem nearby_zero_of_affine_cohomologicalDimension (coeff : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕ) (pos : 0 < N) (ann : (N : R) = 0) (n q : ℕ)
    (dim : topologicalKrullDim U ≤ n) (high : n < q)
    (affine : ∀ (V : Scheme.{0}) (f : V ⟶ Spec (.of Ω)), [LocallyOfFiniteType f] → [IsAffine V] →
      topologicalKrullDim V ≤ n → V.etaleCohomologicalDimension ≤ n + (Spec (.of Ω)).etaleCohomologicalDimension) :
    IsZero ((nearby (R := R) j i coeff).homology q) := by
  apply nearby_zero_of_affine_bound j i coeff q
  intro W ha hd
  let G := (arithmeticPullback j M).obj coeff
  let H := (arithmeticPullback W.hom M).obj G
  let : IsAffine W.left := ha
  have bound := affine W.left (W.hom ≫ g) (hd.trans dim)
  rw [geometricField_cohomologicalDimension Ω, add_zero] at bound
  have := (W.left.etaleCohomologicalDimension_le_iff n).mp bound
    ((L W.left).obj (underlyingAbelian H)) (liftedCoefficient_torsion H N pos ann) q
    (by exact_mod_cast high)
  exact ModuleCat.isZero_iff_subsingleton.mpr (objectSectionsLiftedCohomology W G q).injective.subsingleton

include g in
/-- The Noether normalization step of 0F0V for the nearby cycles in 4.2(i).
Only affine spaces of positive dimension at most n need the numerical bound. -/
theorem nearby_zero_of_affineSpace_bound (coeff : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕ) (pos : 0 < N) (ann : (N : R) = 0) (n q : ℕ)
    (dim : topologicalKrullDim U ≤ n) (high : n < q)
    (spaces : ∀ d, 0 < d → d ≤ n → (Spec (.of (MvPolynomial (Fin d) Ω))).etaleCohomologicalDimension ≤ d) :
    IsZero ((nearby (R := R) j i coeff).homology q) := by
  apply nearby_zero_of_affine_bound j i coeff q
  intro W ha hd
  let : IsAffine W.left := ha
  let G := (arithmeticPullback j M).obj coeff
  let H := (arithmeticPullback W.hom M).obj G
  exact (affineSections_zero_of_affineSpace_bound (X := W.left) (W.hom ≫ g) H N pos ann n q
    (hd.trans dim) high spaces).of_iso (EtaleSlice.etaleObjectCohomology W G q)

attribute [local instance] HasDerivedCategory.standard

include g in
/-- SGA 7 I, 4.3 for isolated closed geometric support with finite-precision
coefficients, reduced to the affine-space bounds in 4.2(i). -/
theorem isolatedSpecialization_of_affineSpace_bound (coeff : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕ) (pos : 0 < N) (ann : (N : R) = 0) (n : ℕ) (dim : topologicalKrullDim U ≤ n)
    (spaces : ∀ d, 0 < d → d ≤ n → (Spec (.of (MvPolynomial (Fin d) Ω))).etaleCohomologicalDimension ≤ d)
    {I k : Type} [Finite I] [Field k] [IsSepClosed k] (points : I → (Spec (.of k) ⟶ Z))
    [∀ t, IsClosedImmersion (points t)] (distinct : Function.Injective fun t ↦ points t default)
    (outside : ∀ q : ℤ, -1 ≤ q → ∀ x : Z, (∀ t, x ≠ points t default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i coeff).homology q))) :
    Function.Surjective (globalSpecialization j i coeff ((n:ℤ)+1)) ∧
      ∀ m : ℤ, (n:ℤ)+1 < m → Function.Bijective (globalSpecialization j i coeff m) :=
  globalSpecialization_isolated points j i coeff n
    (fun q h ↦ nearby_zero_of_affineSpace_bound j i g coeff N pos ann n q dim h spaces) distinct outside

end DimensionGrowth.EtaleNearbyCycles
