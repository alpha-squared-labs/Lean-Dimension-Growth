/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageGermDetection
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneWeightExactSequence
/-! Deligne, Weil II, proof of 3.3.1(f), for finite schemes over a finite field.
A geometric eigenvector is detected at a point defined over a finite extension.
Frobenius equivariance descends its weight, with every complex conjugate. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleBaseChange DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K B L Ω E : Type} [Field K] [CommRing B] [Algebra K B] [Field L] [Algebra K L]
  [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Field E] (b : B →ₐ[K] L) (F : Sheaf (Spec (.of B)).smallEtaleTopology (ModuleCat.{0} E))
local notation "f₀" => Spec.map (CommRingCat.ofHom (algebraMap K B))
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))
local notation "x₀" => Spec.map (CommRingCat.ofHom ((algebraMap L Ω).comp b.toRingHom))
local notation "G" => (push (f₀) E).obj F

omit [IsSepClosed Ω] in
theorem finiteAlgebraPoint_over : x₀ ≫ f₀ = s₀ := by
  rw [← Spec.map_comp]
  apply congrArg (fun a : K →+* Ω ↦ Spec.map (CommRingCat.ofHom a))
  ext c
  exact (congrArg (algebraMap L Ω) (b.commutes c)).trans (IsScalarTower.algebraMap_apply K L Ω c).symm

def finiteAlgebraGerm := directImageGerm f₀ x₀ s₀ (finiteAlgebraPoint_over (Ω := Ω) b) F

theorem finiteAlgebraGerm_action (g : Gal(Ω/L)) :
    (pointMap (RingHom.id K) (g.restrictScalars K)).sheafFiber.app (G) ≫ finiteAlgebraGerm (Ω := Ω) b F =
    finiteAlgebraGerm (Ω := Ω) b F ≫ (pointMap b.toRingHom g).sheafFiber.app F := by
  apply directImageGerm_equivariant
  intro V z
  let h := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have fix : h ≫ x₀ = x₀ := by
    rw [show h ≫ x₀ = _ from (Spec.map_comp _ _).symm]
    apply congrArg (fun j : B →+* Ω ↦ Spec.map (CommRingCat.ofHom j))
    ext c
    exact g.commutes (b c)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift (h ≫ z.left) x₀ _ ≫ _ = (h ≫ pullback.lift z.left x₀ _) ≫ _
    rw [pullback.lift_fst,Category.assoc,pullback.lift_fst]
  · change pullback.lift (h ≫ z.left) x₀ _ ≫ _ = (h ≫ pullback.lift z.left x₀ _) ≫ _
    rw [pullback.lift_snd,Category.assoc,pullback.lift_snd,fix]

section Finite
variable (K B : Type) [Field K] [CommRing B] [Algebra K B]
local notation "Ω₁" => SeparableClosure K
local notation "f₁" => Spec.map (CommRingCat.ofHom (algebraMap K B))
local notation "s₁" => Spec.map (CommRingCat.ofHom (algebraMap K Ω₁))

theorem finiteAlgebraPoint_factors [Algebra.FiniteType K B] (x : Spec (.of Ω₁) ⟶ Spec (.of B)) (hx : x ≫ f₁ = s₁) :
    ∃ (L : FiniteGaloisIntermediateField K Ω₁) (b : B →ₐ[K] L),
      Spec.map (CommRingCat.ofHom ((algebraMap L Ω₁).comp b.toRingHom)) = x := by
  let a := (Spec.preimage x).hom
  have compat := congrArg (fun h ↦ (Spec.preimage h).hom) hx
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at compat
  let φ : B →ₐ[K] Ω₁ := { __ := a, commutes' := DFunLike.congr_fun compat }
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := K) (A := B)
  let s : Set Ω₁ := φ '' (t : Set B)
  let : Finite s := (t.finite_toSet.image φ).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin K s
  have all (c : B) : φ c ∈ L.toIntermediateField := by
    have h : Algebra.adjoin K (t : Set B) ≤ L.toIntermediateField.toSubalgebra.comap φ :=
      Algebra.adjoin_le fun z hz ↦ FiniteGaloisIntermediateField.subset_adjoin K s ⟨z,hz,rfl⟩
    apply h
    rw [ht]
    trivial
  exact ⟨L,φ.codRestrict L.toIntermediateField.toSubalgebra all,Spec.map_preimage x⟩

variable [Module.Finite K B] [Fintype K] {E : Type} [Field E] (F : Sheaf (Spec (.of B)).smallEtaleTopology (ModuleCat.{0} E))
local notation "G₁" => (push (f₁) E).obj F
local notation "T₁" => stalkAction (RingHom.id K) (G₁) (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω₁)⁻¹

local instance finiteGaloisFintype (L : FiniteGaloisIntermediateField K Ω₁) : Fintype L :=
  @Fintype.ofFinite L (Module.finite_of_finite K)

/-- An eigenvalue of the direct image becomes an eigenvalue of a source stalk
after taking the residue-field extension power. -/
theorem finiteDirectImage_eigenvalue_lifts {μ : E} (eig : (T₁).HasEigenvalue μ) :
    ∃ (L : FiniteGaloisIntermediateField K Ω₁) (b : B →ₐ[K] L),
      (stalkAction b.toRingHom F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue
        (μ ^ Module.finrank K L) := by
  classical
  let : PerfectField Ω₁ := Algebra.IsAlgebraic.perfectField K
  have : IsAlgClosed Ω₁ := inferInstance
  have : IsFinite (f₁) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  obtain ⟨x,hx,nz⟩ : ∃ (x : Spec (.of Ω₁) ⟶ Spec (.of B)) (hx : x ≫ f₁ = s₁),
      directImageGerm (f₁) x (s₁) hx F v ≠ 0 := by
    by_contra! zero
    exact hv.2 (finiteDirectImageGerm_detects K f₁ F v zero)
  obtain ⟨L,b,rfl⟩ := finiteAlgebraPoint_factors K B x hx
  refine ⟨L,b,?_⟩
  let g := (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹
  let m := finiteAlgebraGerm (Ω := Ω₁) b F
  have action : m (stalkAction (RingHom.id K) (G₁) (g.restrictScalars K) v) =
      stalkAction b.toRingHom F g (m v) := ConcreteCategory.congr_hom (finiteAlgebraGerm_action b F g) v
  have power : stalkAction (RingHom.id K) (G₁) (g.restrictScalars K) = (T₁) ^ Module.finrank K L :=
    stalk_geometricFrobenius_extension (RingHom.id K) L (G₁)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := m v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
  rw [← action,power,hv.pow_apply,map_smul]
variable [CharZero E]

/-- Weil II, proof of 3.3.1(f), over a finite field. Any prescribed set
of integral pointwise weights is preserved by finite direct image. -/
theorem finiteDirectImage_weights (W : Set ℤ)
    (h : ∀ (L : FiniteGaloisIntermediateField K Ω₁) (b : B →ₐ[K] L) (ν : E),
      (stalkAction b.toRingHom F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue ν → ∃ w ∈ W, IsIntegral ℚ ν ∧
        ∀ z ∈ (minpoly ℚ ν).aroots ℂ, ‖z‖ = (Fintype.card L : ℝ) ^ ((w : ℝ) / 2))
    {μ : E} (eig : (T₁).HasEigenvalue μ) : ∃ w ∈ W, IsIntegral ℚ μ ∧
      ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = (Fintype.card K : ℝ) ^ ((w : ℝ) / 2) := by
  obtain ⟨L,b,up⟩ := finiteDirectImage_eigenvalue_lifts K B F eig
  obtain ⟨w,hw,alg,weights⟩ := h L b _ up
  rw [Module.card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow] at weights
  exact ⟨w,hw,weilWeight_of_pow (Nat.cast_nonneg _) (Module.finrank_pos (R := K) (M := L)) alg weights⟩

theorem finiteDirectImage_pure (w : ℤ)
    (h : ∀ (L : FiniteGaloisIntermediateField K Ω₁) (b : B →ₐ[K] L) (ν : E),
      (stalkAction b.toRingHom F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue ν → IsIntegral ℚ ν ∧
        ∀ z ∈ (minpoly ℚ ν).aroots ℂ, ‖z‖ = (Fintype.card L : ℝ) ^ ((w : ℝ) / 2))
    {μ : E} (eig : (T₁).HasEigenvalue μ) : IsIntegral ℚ μ ∧
      ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = (Fintype.card K : ℝ) ^ ((w : ℝ) / 2) := by
  simpa only [Set.mem_singleton_iff, exists_eq_left] using
    finiteDirectImage_weights K B F {w} (fun L b ν e ↦ ⟨w,rfl,h L b ν e⟩) eig

theorem finiteDirectImage_weightsLE (w : ℤ)
    (h : ∀ (L : FiniteGaloisIntermediateField K Ω₁) (b : B →ₐ[K] L),
      eigenweightsLE (Fintype.card L) w (stalkAction b.toRingHom F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹)) : eigenweightsLE (Fintype.card K) w (T₁) :=
  fun _ e ↦ finiteDirectImage_weights K B F (Set.Iic w) h e

end Finite
end DimensionGrowth.Deligne
