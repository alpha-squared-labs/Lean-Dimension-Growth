/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKernelTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityModuleUniverseLift
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Intrinsic precision quotients for the actual order-linear multiplier
kernel. This is a statement about the coefficient sheaves before integration. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Quotients
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {A B : C} {p : A ⟶ B} {a : ℕ} (P : IsScalarQuotient p a)

include P in
/-- Intrinsic scalar quotients are cokernels, hence survive right exact
additive functors even when the scalar extension is nonflat. -/
theorem scalarQuotient_map (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] :
    IsScalarQuotient (F.map p) a := by
  let S := ShortComplex.mk (a • 𝟙 A) p P.zero
  have : Epi S.g := P.epi
  have exact : S.Exact := P.exact
  have h := (S.map F).exact_and_epi_g_iff_g_is_cokernel.mpr
    ⟨CokernelCofork.mapIsColimit _ exact.gIsCokernel F⟩
  have m : F.map (a • 𝟙 A) = a • 𝟙 (F.obj A) := by rw [Functor.map_nsmul,F.map_id]
  have z : (a • 𝟙 (F.obj A)) ≫ F.map p = 0 := by rw [← m,← F.map_comp,P.zero,F.map_zero]
  refine ⟨h.2,z,?_⟩
  exact (ShortComplex.exact_iff_of_iso (S₁ := S.map F) (S₂ := ShortComplex.mk _ _ z)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by change 𝟙 _ ≫ (a • 𝟙 _) = F.map (a • 𝟙 A) ≫ 𝟙 _; rw [Category.id_comp,Category.comp_id,m])
      (by change 𝟙 _ ≫ F.map p = F.map p ≫ 𝟙 _; simp))).mp h.1

include P in
theorem scalarQuotient_of_iso {A' B' : C} {q : A' ⟶ B'} (u : A ≅ A') (v : B ≅ B')
    (comm : p ≫ v.hom = u.hom ≫ q) : IsScalarQuotient q a := by
  have ep : Epi p := P.epi
  have hp : a • p = 0 := by simpa only [Preadditive.nsmul_comp,Category.id_comp] using P.zero
  have z : (a • 𝟙 A') ≫ q = 0 := by
    apply (cancel_epi u.hom).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,← comm,← Preadditive.nsmul_comp,hp,zero_comp,comp_zero]
  have e : ShortComplex.mk (a • 𝟙 A) p P.zero ≅ ShortComplex.mk (a • 𝟙 A') q z :=
    ShortComplex.isoMk u u v (by simp) comm.symm
  have eq : q = u.inv ≫ p ≫ v.hom := by rw [comm,u.inv_hom_id_assoc]
  exact ⟨eq ▸ inferInstance, z,(ShortComplex.exact_iff_of_iso e).mp P.exact⟩
end Quotients

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "step" n:arg => (homOfLE (Nat.le_succ n)).op

/-- The target of the actual reduction from precision n+1 is the quotient
of the upper phase sheaf by its own scalar multiples of 2^n. -/
theorem orderPhaseDiagram_scalarQuotient (odd : ringChar k ≠ 2)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A) (n : ℕ) :
    IsScalarQuotient ((orderTraceDiagram ι ψ L r).map (step n)) (2^n) := by
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let F := extendCoeff (Spec (.of A)) (π)
  have : F.IsLeftAdjoint := (coeffAdj _ (π)).isLeftAdjoint
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := F.additive_of_preservesBinaryBiproducts
  let e := Functor.isoWhiskerRight (traceCoordinateTowerIso L r odd).symm F ≪≫ traceOrderDiagramIso ι ψ L r
  exact scalarQuotient_of_iso (scalarQuotient_map (phaseLevel_scalarQuotient (k := k) r n) F)
    (e.app _) (e.app _) (e.hom.naturality (step n))

/-- The precision maps of the multiplier kernel tower have intrinsic
quotient targets on the big-universe small étale site. -/
theorem multiplierKernelTower_scalarQuotient (odd : ringChar k ≠ 2) (n : ℕ) :
    IsScalarQuotient ((multiplierKernelTower ι ψ L).map (step n)) (2^n) := by
  let X := Spec (CommRingCat.of (Polynomial L))
  let U := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) X
  have : U.Additive := ⟨by intros; rfl⟩
  exact scalarQuotient_map (orderPhaseDiagram_scalarQuotient ι ψ L odd (Polynomial.X : Polynomial L) n) U

end DimensionGrowth.BettiPhaseGraph
