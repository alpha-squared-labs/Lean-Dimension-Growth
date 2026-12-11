/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniCoverFieldChange
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedAffineBertiniSystem
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPullbackTrivialization

/-! The equation of the actual specialized divisor in the tensor product
of the original affine algebra with the chosen finite constant field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini Stacks.Bertini.AffineFamily
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option quotPrecheck false
set_option autoImplicit false

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (V : Submodule k (AffineFamily.sections k R)) [FiniteDimensional k V]
    (K : Type) [Field K] [Algebra k K] (a : Fin (Module.finrank k V) → K)
local notation "D" => family V
local notation "B" => R ⊗[k] K
local notation "v" i:arg => (toSections R).symm (((Module.finBasis k V) i : V) : AffineFamily.sections k R)

/-- The basis functions of the original linear system, with coefficients
in the field of definition of its specialized member. -/
def affineBertiniMember : B := ∑ i, (v i) ⊗ₜ[k] a i

/-- Passing to the new field preserves independence of the basis functions.
Thus vanishing of the equation forces all the chosen coordinates to vanish. -/
theorem affineBertiniMember_eq_zero_iff : affineBertiniMember V K a = 0 ↔ a = 0 := by
  classical
  let ev : V →ₗ[k] R :=
    { toFun := fun w ↦ (toSections R).symm (w : AffineFamily.sections k R)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c w ↦ (toSections_symm_smul k R c (w : AffineFamily.sections k R)).trans (Algebra.smul_def c _).symm }
  have inj : Function.Injective ev := fun x y eq ↦ Subtype.ext ((toSections R).symm.injective eq)
  have ind : LinearIndependent k (fun i ↦ v i) :=
    (Module.finBasis k V).linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr inj)
  have independent := Module.Flat.linearIndependent_one_tmul (S:=K) ind
  constructor
  · intro zero
    have eq := congrArg (TensorProduct.comm k R K) zero
    simp only [affineBertiniMember,map_sum,TensorProduct.comm_tmul,map_zero] at eq
    apply funext
    apply Fintype.linearIndependent_iff.mp independent a
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using eq
  · rintro rfl
    simp [affineBertiniMember]

/-- Every prime above a prescribed base point contains the specialized
equation when all original basis functions vanish at that point. -/
theorem affineBertiniMember_mem_above (m : Ideal R) (vanish : ∀ w : V, (toSections R).symm (w : AffineFamily.sections k R) ∈ m)
    (P : Ideal (B)) (above : m ≤ P.comap Algebra.TensorProduct.includeLeftRingHom) :
    affineBertiniMember V K a ∈ P := by
  apply Ideal.sum_mem
  intro i _
  have h : (v i) ⊗ₜ[k] (1 : K) ∈ P := above (vanish ((Module.finBasis k V) i))
  simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using P.mul_mem_right (1 ⊗ₜ[k] a i) h

private theorem toSections_map {A C : Type} [CommRing A] [CommRing C] (u : A →+* C) (x : A) :
    (Spec.map (CommRingCat.ofHom u)).appTop ((toSections A) x) = toSections C (u x) := by
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom u)).appTop) x = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- In the tensor product chart, the arithmetic zero scheme has precisely the
principal equation of the original basis functions with the chosen coefficients. -/
theorem arithmeticBertiniDivisor_tensorSupport :
    (pullbackSpecIso k R K).inv ⁻¹' ((D).specializedDivisor K a).supportSet =
      PrimeSpectrum.zeroLocus {affineBertiniMember V K a} := by
  let i := (pullbackSpecIso k R K).inv
  let r : R →+* B := Algebra.TensorProduct.includeLeftRingHom
  let s : K →+* B := Algebra.TensorProduct.includeRight.toRingHom
  let p := Spec.map (CommRingCat.ofHom r)
  let c (j : Fin (Module.finrank k V)) := toSections (B) (s (a j))
  have coeff (j) : i.appTop ((D).baseChangeScalar K (a j)) = c j := by
    change (((D).baseChangeToSpec K).appTop ≫ i.appTop) ((toSections K) (a j)) = _
    rw [← Scheme.Hom.comp_appTop,show i ≫ (D).baseChangeToSpec K = Spec.map (CommRingCat.ofHom s)
      from pullbackSpecIso_inv_snd k R K]
    exact toSections_map s _
  have eq := zeroScheme_sum_smul_comap (D).L ((D).baseChangeToX K) i p (pullbackSpecIso_inv_fst k R K)
    ((D).baseChangeScalar K ∘ a) c coeff (fun j ↦ (D).sectionOf ((D).basis j))
  have h : (∑ j, c j * p.appTop (Scheme.Modules.Hom.app (Iso.refl (D).L).hom ⊤ ((D).sectionOf ((D).basis j)))) =
      toSections (B) (affineBertiniMember V K a) := by
    rw [affineBertiniMember,map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c j * p.appTop ((((Module.finBasis k V) j : V) : AffineFamily.sections k R)) = _
    rw [←(toSections R).apply_symm_apply (((Module.finBasis k V) j : V) : AffineFamily.sections k R),toSections_map]
    rw [←map_mul]
    congr 1
    change (1 ⊗ₜ[k] a j) * ((v j) ⊗ₜ[k] 1) = _
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,RingEquiv.symm_apply_apply]
  have support : i ⁻¹' ((D).specializedDivisor K a).supportSet =
      (((D).specializedDivisor K a).comap i).supportSet := by
    ext x
    simp only [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,Scheme.IdealSheafData.support_comap]
    rfl
  refine (support.trans (congrArg Scheme.IdealSheafData.supportSet eq.symm)).trans ?_
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U:=⟨⊤,isAffineOpen_top _⟩) trivial,
    Stacks.Divisors.zeroScheme_ideal_top_sum_smul p (D).L (Iso.refl _) c, h, Scheme.zeroLocus_span, Spec_zeroLocus,
    preimage_ΓSpecIso_inv_singleton]
  change x ∈ PrimeSpectrum.zeroLocus {(toSections (B)).symm (toSections (B) (affineBertiniMember V K a))} ↔ _
  rw [RingEquiv.symm_apply_apply]

end DimensionGrowth
