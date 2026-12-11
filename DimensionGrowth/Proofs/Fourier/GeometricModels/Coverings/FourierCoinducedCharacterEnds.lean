/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierCharacterFieldConductor
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank

/-! The outer compact cohomology groups for finite-index coinduced nontrivial
character lines on the geometric punctured projective line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module Stacks.EtaleCohomology Stacks.GroupCohomology
open scoped WithZero Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Induction
variable {S G : Type} [Field S] [Group G] (H : Subgroup G) [H.FiniteIndex] (χ : H →* Sˣ)
local notation "σ" => characterLine χ
local notation "τ" => Representation.coind H.subtype (σ)

/-- Every invariant linear map out of the coinduced line is zero. The target
may belong to the larger universe of geometric stalk coinvariants. -/
theorem coindCharacter_fixedMap_eq_zero (nt : χ ≠ 1) {V : Type*} [AddCommGroup V] [Module S V]
    (q : Representation.coindV H.subtype (σ) →ₗ[S] V) (fixed : ∀ g v, q ((τ) g v) = q v) : q = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : H, (χ h : S) ≠ 1 := by
    by_contra! eq
    exact nt (MonoidHom.ext fun h ↦ Units.ext (eq h))
  let e := Representation.indCoindEquiv (σ)
  let p := q.comp e.toLinearEquiv.toLinearMap
  have hp (g : G) (z) : p (Representation.ind H.subtype (σ) g z) = p z := by
    exact (congrArg q (LinearMap.congr_fun (e.isIntertwining' g) z)).trans (fixed g (e z))
  let m := Representation.IndV.mk H.subtype (σ)
  have same (g : G) (v : S) : p (m g v) = p (m 1 v) := by
    simpa only [m, Representation.ind_mk, one_mul, inv_inv] using hp g⁻¹ (m 1 v)
  have bal (v : S) : m 1 ((σ) h v) = m (h⁻¹ : H) v := by
    simpa only [m, Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      InvMemClass.coe_inv, inv_inv, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Representation.ofMulAction_single, smul_eq_mul, mul_one] using
      Representation.Coinvariants.mk_tmul_inv ((Representation.leftRegular S G).comp H.subtype)
        (σ) (MonoidAlgebra.single 1 1) v h⁻¹
  have zero (v : S) : p (m 1 v) = 0 := by
    have a := (congrArg p (bal v)).trans (same _ v)
    change p (m 1 ((χ h : S) • v)) = p (m 1 v) at a
    rw [map_smul, map_smul] at a
    exact (smul_eq_zero.mp (show ((χ h : S)-1) • p (m 1 v) = 0 by
      rw [sub_smul, one_smul, a, sub_self])).resolve_left (sub_ne_zero.mpr hh)
  have allZero : p = 0 := Representation.IndV.hom_ext _ _ fun g ↦
    LinearMap.ext fun v ↦ (same g v).trans (zero v)
  ext v
  obtain ⟨u, rfl⟩ := e.toLinearEquiv.surjective v
  exact LinearMap.congr_fun allZero u

/-- A nontrivial inducing character gives a geometrically nontrivial
representation after pullback through any surjection. -/
theorem coindCharacter_nontrivial_comp (nt : χ ≠ 1) {Γ : Type*} [Group Γ] (π : Γ →* G)
    (onto : Function.Surjective π) : ∃ g, ((τ).comp π) g ≠ 1 := by
  by_contra! trivial
  have : Nonempty (Quotient (QuotientGroup.rightRel H)) := ⟨Quotient.mk _ (1 : G)⟩
  let e : Representation.coindV H.subtype (σ) ≃ₗ[S] (Quotient (QuotientGroup.rightRel H) → S) :=
    TauCeti.Rep.coindSubtypeEquivPi (S := H) (Rep.of (σ))
  have : Nontrivial (Representation.coindV H.subtype (σ)) := e.toEquiv.nontrivial
  have z := coindCharacter_fixedMap_eq_zero H χ nt (LinearMap.id (R := S)) (by
    intro g v
    obtain ⟨r,rfl⟩ := onto g
    exact LinearMap.congr_fun (trivial r) v)
  obtain ⟨v, hv⟩ := exists_ne (0 : Representation.coindV H.subtype (σ))
  exact hv (LinearMap.congr_fun z v)

end Induction

section Curve
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable {K S G : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [Field S] [Finite S]
    [CharP S 2] [Group G] (H : Subgroup G) [H.FiniteIndex] (χ : H →* Sˣ)
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    [Finite (punctures K j)] (π : GeometricGroup K →* G)
local notation "σ" => Representation.coind H.subtype (characterLine χ)
variable (A : GenericCurveLocalSystem K j ((Representation.coind H.subtype (characterLine χ)).comp π))
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "x₀" => curveGeometricGenericPoint K j
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (x₀) S
local notation "monodromy" => (D).functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩

/-- The actual coinduced local system on its given open has zero compact
groups in degrees zero and two, without a nonempty-boundary hypothesis. -/
theorem GenericCurveLocalSystem.compactEnds_of_coindCharacter (nt : χ ≠ 1)
    (onto : Function.Surjective π) : Subsingleton ((fourierCompactModuleFunctor j S 0).obj A.F) ∧
      Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  refine ⟨A.compactZero_of_nontrivial (coindCharacter_nontrivial_comp H χ nt π onto), ?_⟩
  apply A.compactTwo_of_coinvariants
  have : ConnectedSpace (X).obj := IrreducibleSpace.connectedSpace U
  let q := Stacks.Trace.coinvariantsMk (finiteTypeContinuousModuleRepresentation S _ (monodromy))
  let f := q.comp A.linearFibre.toLinearMap
  have z : f = 0 := coindCharacter_fixedMap_eq_zero H χ nt f (by
    intro g v
    obtain ⟨r,rfl⟩ := onto g
    change q (A.linearFibre (((σ).comp π) r v)) = q (A.linearFibre v)
    rw [A.linearEquivariant]
    apply Stacks.Trace.coinvariantsMk_group_action)
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective _).comp A.linearFibre.surjective y
  exact LinearMap.congr_fun z v

/-- On any finite puncturing, the compact Euler characteristic of the
nontrivial coinduced character is minus the actual first compact rank. -/
theorem GenericCurveLocalSystem.compactEuler_coindCharacter (nt : χ ≠ 1) (onto : Function.Surjective π) :
    A.compactEuler = -(finrank S ((fourierCompactModuleFunctor j S 1).obj A.F) : ℤ) := by
  obtain ⟨hz,ht⟩ := A.compactEnds_of_coindCharacter H χ π nt onto
  simp only [GenericCurveLocalSystem.compactEuler, moduleCurveEuler, Nat.cast_zero, zero_sub, add_zero,
    Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor j S 0).obj A.F),
    Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor j S 2).obj A.F)]

end Curve

section Marked
open TauCeti
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q) (S : Type) [Field S] [Finite S] [CharP S 2]
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)
local notation "lineClass" η:arg => residualClass (FDRep.of (characterLine η))
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)

/-- For two equal-kernel characters on the common Galois cover it suffices
to compare first compact ranks on the original marked open when the
characters are nontrivial. The trivial case requires no rank comparison. -/
theorem CommonConductorCover.eulerDefectOver_induced_eq_of_firstRank
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (χ ψ : H →* Sˣ) (same : χ.ker = ψ.ker)
    (first : χ ≠ 1 → ψ ≠ 1 →
      ∀ (A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res)))
        (B : GenericCurveLocalSystem (Alg k) D.u ((induce H ψ).comp (res))),
          finrank S ((fourierCompactModuleFunctor D.u S 1).obj A.F) =
            finrank S ((fourierCompactModuleFunctor D.u S 1).obj B.F)) :
    C.eulerDefectOver D S descends odd (indK0 S H (lineClass χ)) =
      C.eulerDefectOver D S descends odd (indK0 S H (lineClass ψ)) := by
  by_cases trivial : χ = 1
  · have hψ : ψ = 1 := MonoidHom.ker_eq_top_iff.mp (same.symm.trans (MonoidHom.ker_eq_top_iff.mpr trivial))
    rw [trivial, hψ]
  have nt : ψ ≠ 1 := fun eq ↦ trivial (MonoidHom.ker_eq_top_iff.mp (same.trans (MonoidHom.ker_eq_top_iff.mpr eq)))
  let := Fintype.ofEquiv P D.boundary
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  apply C.eulerDefectOver_induced_eq_of_compactEuler D S descends odd H χ ψ same
  intro A B
  rw [A.compactEuler_coindCharacter H χ (res) trivial (AlgEquiv.restrictNormalHom_surjective _),
    B.compactEuler_coindCharacter H ψ (res) nt (AlgEquiv.restrictNormalHom_surjective _), first trivial nt A B]

end Marked
end DimensionGrowth.Fourier
